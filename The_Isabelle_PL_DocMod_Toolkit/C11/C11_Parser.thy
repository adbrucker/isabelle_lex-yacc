(******************************************************************************
 * Copyright (c) University of Exeter, UK
 *
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * * Redistributions of source code must retain the above copyright notice, this
 *
 * * Redistributions in binary form must reproduce the above copyright notice,
 *   this list of conditions and the following disclaimer in the documentation
 *   and/or other materials provided with the distribution.
 *
 * THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
 * AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
 * IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
 * ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
 * LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
 * CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
 * SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
 * INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
 * CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
 * ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
 * POSSIBILITY OF SUCH DAMAGE.
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory C11_Parser
  imports "PL_DocMod_Base.LexYacc_State" "C11_Ast"
begin

text\<open>
  This theory formalizes the ANSI C11 grammar as a ml-lex/ml-yacc lexer/parser
  pair, ported from the reference grammar published at
  \<^verbatim>\<open>https://www.quut.com/c/ANSI-C-grammar-y.html\<close> (Yacc) and
  \<^verbatim>\<open>https://www.quut.com/c/ANSI-C-grammar-l-2011.html\<close> (Lex), based on the 2011
  ISO C standard. Semantic actions build a real abstract syntax tree, defined in
  \<^verbatim>\<open>c11_ast.ML\<close> (a hand-pruned port of the \<^verbatim>\<open>Isabelle_C\<close> AFP entry's own C11 AST)
  and instantiated here with \<^verbatim>\<open>Position.T\<close> as the position/annotation type: every
  \<^verbatim>\<open>cXxx\<close> constructor's own trailing field is a \<^verbatim>\<open>Position.T nodeInfo\<close>, which
  carries not just a position but also, where present, the source comments and
  \<open>@tag \<open>...\<close>\<close> antiquotations attached to that node (see \<^verbatim>\<open>C11_Comments\<close>, below,
  and the \<^verbatim>\<open>merge_nodeInfo\<close>/\<^verbatim>\<open>nodeInfo_of_CXxx\<close> family in \<^verbatim>\<open>c11_ast.ML\<close> itself).
  The grammar's own start symbol accepts a bare identifier, a standalone
  expression, a standalone statement, or a whole translation unit, wrapping
  whichever one actually matched into \<^verbatim>\<open>root\<close>'s \<open>Id\<close>/\<open>Expr\<close>/\<open>Stmt\<close>/\<open>Units\<close> case
  respectively - a bare identifier resolves to \<open>Id\<close>, not to the (also
  grammatically valid) one-token \<open>Expr\<close> reading, since \<open>start_rule\<close> lists the
  \<open>IDENTIFIER\<close> alternative first and ml-yacc's reduce/reduce conflict resolution
  favours the earlier-declared rule. A handful of deliberate, documented
  simplifications keep this a tractable single pass rather than a full semantic
  C front-end: array-declarator type-qualifier lists are dropped (\<^verbatim>\<open>cArraySize\<close>
  has no room for them); a parenthesized declarator that itself has a pointer
  prefix \<^emph>\<open>and\<close> further suffixes attached outside the parens does not get fully
  correct suffix-binding precedence (the classic C "declarator inversion"
  problem, needing a genuine closure-based rewrite to solve properly);
  \<open>_Imaginary\<close> maps onto the same \<open>CComplexType\<close> as \<open>_Complex\<close>, since
  \<^verbatim>\<open>c11_ast.ML\<close>'s \<open>cTypeSpecifier\<close> - inherited from language-c - has no separate
  case for it; and a small fragment of the C preprocessor is recognized directly
  and kept as genuine AST nodes rather than being silently discarded - see the
  dedicated paragraph on \<open>preproc_directive\<close> below for exactly which forms and
  how \<^verbatim>\<open>c11_ast.ML\<close>'s \<open>cPreprocDirective\<close>/\<open>CPPExt\<close> represent them.
  Constant-literal parsing (integer bases/suffixes, character/string escapes) is
  similarly modest rather than exhaustive; see the comments on
  \<open>parse_c_integer\<close>/\<open>parse_c_char\<close>/\<open>unescape_c\<close> below. Following the reference
  grammar's own note, an identifier is lexed as \<open>TYPEDEF_NAME\<close> (carrying its own
  text, unlike the reference grammar's bare token) exactly when \<^verbatim>\<open>C11_Typedefs\<close>
  (below) has, at some earlier point in the session, seen it declared by a real
  \<open>typedef\<close> - a small amount of lexer feedback, the classic mechanism this
  disambiguation needs, added specifically so headers such as
  \<open>setjmp.h\<close>/\<open>stdarg.h\<close> (whose own declarations are *entirely* built from
  \<open>typedef\<close>'d names, \<open>jmp_buf\<close>/\<open>va_list\<close>) can be declared via \<open>c11_predef\<close>
  (\<^verbatim>\<open>C11.thy\<close>) at all. \<open>ENUMERATION_CONSTANT\<close> remains unproduced - an enum
  constant's own use is syntactically indistinguishable from an ordinary
  identifier's (both reduce through \<open>IDENTIFIER\<close>/\<open>CVar\<close>), so recognizing it
  lexically was never actually needed for \<open>C11_AnaEval.thy\<close>'s own enum-constant
  declaration/use hyperlinking (\<open>walk_decl_specs\<close>), unlike \<open>TYPEDEF_NAME\<close>, which
  is needed just to \<^emph>\<open>parse\<close> a later use of the name as a type at all. The
  grammar has two known shift/reduce conflicts (the dangling \<open>ELSE\<close> and the
  \<open>ATOMIC\<close>/\<open>type_name\<close> ambiguity), both correctly resolved by ml-yacc's default
  shift preference, exactly as documented for the reference grammar.

  As a departure from the reference grammar (which assumes translation phases
  1..5, including preprocessing, have already run), this theory additionally
  recognizes a small fragment of the C preprocessor directly (ISO C11 6.10,
  Annex A.3), kept as genuine \<open>preproc_directive\<close> syntax tree nodes usable
  wherever an external declaration may appear, rather than being silently
  discarded like a comment:

  \<^item> \<open>#include <file>\<close> and \<open>#include "file"\<close>. The lexer switches into a dedicated
    \<open>INCLUDE\<close> start state right after \<open>#include\<close> so that the header name's \<open>< >\<close>
    delimiters are not confused with the relational/shift operators.
  \<^item> \<open>#define name expr\<close> and \<open>#define name(arg1, \<dots>, argn) expr\<close>, a simplified
    object-like/function-like macro definition: matching the C standard's own
    juxtaposed replacement-list syntax, including its whitespace-sensitive
    disambiguation (no space before \<open>(\<close> means function-like; any space means
    object-like, the \<open>(\<close> then just starting an ordinary parenthesized
    sub-expression of the replacement) - a dedicated \<open>DEFINE\<close> lexer start
    state decides this the moment the macro's own name is lexed, reporting a
    fused \<open>DEFINE_LPAREN\<close> token when the two are genuinely adjacent, so the
    grammar itself never has to resolve the ambiguity a bare one-token
    lookahead could not - but with a syntactic constant expression as the
    replacement body rather than an arbitrary preprocessing-token sequence.
  \<^item> \<open>#ifdef name \<dots> #endif\<close>, \<open>#ifndef name \<dots> #endif\<close>, and their \<open>#else\<close> variants,
    bracketing a (possibly empty) sequence of external declarations. Since
    \<open>#else\<close> would otherwise clash with the \<open>ELSE\<close> keyword of \<open>if\<dots>else\<close>, it is
    lexed as the separate token \<open>PP_ELSE\<close>.

  This fragment is purely syntactic, not a real preprocessor: \<open>#define\<close> does not
  perform macro expansion, and \<open>#ifdef\<close>/\<open>#ifndef\<close> do not consult a
  macro-definition table to decide which branch is live: \<^emph>\<open>both\<close> branches must
  simply be syntactically well-formed.
\<close>

section\<open>Relation to Isabelle/C (AFP)\<close>

text\<open>
  This theory is a small-scale, from-scratch counterpart to the \<^verbatim>\<open>Isabelle_C\<close> AFP
  entry (Tuong and Wolff, \<^url>\<open>https://www.isa-afp.org/entries/Isabelle_C.html\<close>),
  which provides a full C11/C18 front-end for Isabelle built around its \<^emph>\<open>own\<close>
  hand-written, PIDE-integrated incremental lexer/parser (\<^verbatim>\<open>C_Lex\<close>, \<^verbatim>\<open>C_Parser\<close>,
  \<^verbatim>\<open>C_Grammar_Rule\<close>, \<open>\<dots>\<close>). This theory deliberately does \<^emph>\<open>not\<close> depend on
  \<^verbatim>\<open>Isabelle_C\<close> or its machinery; the point is to see how far the same
  \<^emph>\<open>user-facing shape\<close> can be reproduced on top of the generic, off-the-shelf
  \<^verbatim>\<open>ml_lex_yacc\<close> command of this \<^verbatim>\<open>Isabelle_Lex-Yacc\<close> framework instead - i.e.
  plain ml-lex/ml-yacc, not a bespoke parser combinator. Three aspects of
  \<^verbatim>\<open>Isabelle_C\<close>'s interface are mirrored here, each necessarily only a syntactic
  sliver of the original:

  \<^enum> \<^bold>\<open>Inline and file-based entry points.\<close> \<^verbatim>\<open>Isabelle_C\<close>'s \<^verbatim>\<open>C \<open>...\<close>\<close> command
    (inline source) and \<^verbatim>\<open>C_file \<open>path\<close>\<close> command (external \<open>.c\<close> file, read
    relative to the theory's master directory) correspond here to \<open>c11 \<open>...\<close>\<close>
    and \<open>c11_file \<open>path\<close>\<close> below - the latter built directly on
    \<^verbatim>\<open>Resources.parse_file\<close> / \<^verbatim>\<open>Token.file_source\<close>, the same Isabelle/Pure
    machinery used by the built-in \<^verbatim>\<open>ML_file\<close>/\<^verbatim>\<open>SML_file\<close> commands, so that file
    positions and build-dependency tracking come for free.
  \<^enum> \<^bold>\<open>Antiquotation-carrying comments.\<close> \<^verbatim>\<open>Isabelle_C\<close> lets \<open>/*@ \<dots> */\<close> and \<open>//@ \<dots>\<close>
    comments carry Isar-level \<^emph>\<open>annotation commands\<close> (\<open>ensures\<close>, \<open>invariant\<close>, a
    user-registered \<open>setup \<open>...\<close>\<close>, \<open>\<dots>\<close>), spliced into the surrounding C syntax
    tree and executed as the file is processed. Here, the lexer instead
    \<^emph>\<open>lexically\<close> recognizes the shape \<open>@tag(level) \<open>...\<close>\<close> - an \<open>@\<close>-prefixed tag,
    an optional parenthesized integer \<open>level\<close> (\<open>0\<close> when omitted, e.g. plain
    \<open>@tag \<open>...\<close>\<close>), optionally followed by whitespace, and a body - either a
    properly-nested Isabelle cartouche \<open>\<open>\<dots>\<close>\<close> or, as an equivalent alternative
    notation, a double-quoted string \<open>"\<dots>"\<close> - reporting both as PIDE markup
    (\<^ML>\<open>Markup.antiquote\<close> / \<^ML>\<open>Markup.cartouche\<close> for the cartouche spelling,
    \<^ML>\<open>Markup.antiquote\<close> alone for the tag+string spelling since it is matched as
    a single token) instead of discarding them as opaque comment text. Nothing
    is \<^emph>\<open>executed\<close>: this recognizer has no notion of an annotation command
    language, only of where one \<^emph>\<open>could\<close> be hooked in later. Since a cartouche
    can nest, recognizing it needs more than one regular-expression rule and a
    small amount of \<^verbatim>\<open>lex_user_declarations\<close> state (a depth counter); see the
    \<open>ANTIQ\<close> lexer state below for how that turns into a well-defined
    \<^emph>\<open>non-expert-mode\<close> ml-lex specification - no \<open>[expert]\<close> switch turned out to
    be necessary after all. A double-quoted body, by contrast, cannot nest, so
    \<open>@tag(level) "..."\<close> is matched by a single, longer regular-expression
    alternative competing with the plain \<open>@tag(level)\<close> one for the same input -
    ml-lex's usual longest-match rule then picks the string-body alternative
    whenever a quote genuinely follows the tag (with only horizontal whitespace
    in between, never across other text or a newline), and falls back to the
    plain, bodyless tag match otherwise; this is what keeps an unrelated \<open>"\<close>
    elsewhere in a comment (an apostrophe-free quotation, say) from ever being
    mistaken for an antiquotation body - unlike the cartouche form, which (see
    below) is recognized whenever it occurs in a comment, tag or no tag.
    Comments and antiquotations are, beyond that markup, now also genuinely
    \<^emph>\<open>registered\<close>: \<^verbatim>\<open>C11_Comments\<close> (defined just above the lexer/parser
    definition, \<^verbatim>\<open>SML_import\<close>ed into the lex/yacc sandbox the same way
    \<^verbatim>\<open>YaccLib.thy\<close> already does for \<^verbatim>\<open>Position\<close>/\<open>Markup\<close>) accumulates raw text and
    antiquotation fragments as the lexer scans them and attaches each batch to
    whichever real token follows, so the grammar can fold them into that token's
    \<^verbatim>\<open>nodeInfo\<close> once it decides which AST node owns them - see the fuller
    rationale on \<^verbatim>\<open>C11_Comments\<close> itself for why attachment happens at the token's
    own lex time rather than at the point some later LALR(1) reduction gets
    around to it. Recognizing a genuine nested cartouche this way surfaced a
    latent, previously invisible bug in \<open>OPENCART\<close>/\<open>CLOSECART\<close> themselves.
    Isabelle's cartouche-open and cartouche-close symbols are each spelled, in
    the raw source text ml-lex's generated scanner actually reads character by
    character, as a literal backslash followed by an angle-bracketed name -
    seven and eight raw characters respectively, not one special codepoint. As a
    plain ml-lex regular expression this needs \<^emph>\<open>three\<close> backslashes, not one: one
    escaped pair to match that leading literal backslash, and a second escaped
    pair for the angle bracket right after it, since a bare, unescaped angle
    bracket is ml-lex's own syntax for a start-state prefix (as in the
    \<open><INITIAL>\<close> seen throughout the rules below) rather than a literal character
    - the letters of the symbol's name and its closing angle bracket need no
    escaping of their own. With only one backslash, as the original definitions
    had it, the pattern silently compiled to matching the six-character
    angle-bracketed name alone, missing its leading backslash - invisible before
    now because the antiquotation content it should have captured was simply
    discarded either way.
  \<^enum> \<^bold>\<open>The lexer test suite.\<close> \<^verbatim>\<open>Isabelle_C\<close>'s own lexer/parser stress tests live in
    \<^verbatim>\<open>C11-FrontEnd/examples/C0.thy\<close> (obfuscated/adversarial C, comment nesting,
    preprocessor directives, and a battery of real-world \<open>.c\<close> files borrowed
    from the \<^verbatim>\<open>parser_menhir\<close> C11 conformance suite) and
    \<^verbatim>\<open>C11-FrontEnd/examples/C1.thy\<close> (AST access and the annotation-command
    examples referenced above). The test sections further below adapt what is in
    scope for a bare recognizer without a symbol table or macro expansion from
    both files - comment nesting, the \<open>@tag \<open>...\<close>\<close> examples, and (where the
    underlying \<open>.c\<close> files are locally available) \<open>c11_file\<close> on a handful of
    \<^verbatim>\<open>parser_menhir\<close> tests - while using \<open>c11_reject\<close> to document, rather than
    silently skip, the constructs that fall outside this fragment's scope (real
    \<open>#define\<close>/\<open>#if\<close>/\<open>#elif\<close>, backslash-newline splicing, \<open>_Pragma\<close>).

\<close>

section\<open>The Lex/Yacc Definition\<close>

text\<open>
  Comment/antiquotation bookkeeping, kept outside \<open>lex_user_declarations\<close>/
  \<open>yacc_user_declarations\<close> deliberately: the two become two \<^emph>\<open>separate\<close>
  generated SML structures (\<^verbatim>\<open>C11Lex\<close> vs. \<^verbatim>\<open>C11LrVals\<close>, linked together only
  afterwards, per \<open>YaccLib.thy\<close>'s \<open>linker\<close>), so a ref declared inside one is
  not visible from the other - yet comments are discovered by the \<^emph>\<open>lexer\<close>
  while the \<^emph>\<open>grammar\<close> is what knows which AST node should own them. A
  plain top-level structure, \<open>SML_import\<close>ed into the lex/yacc sandbox the
  same way \<open>YaccLib.thy\<close> already does for \<open>Position\<close>/\<open>Markup\<close> (and exactly
  how \<open>Datalog.thy\<close> exposes its own \<open>Datalog_AST\<close>), is visible from both.

  Comments are attached to the \<^emph>\<open>token\<close> whose start position they
  immediately precede, not to whatever the parser happens to be reducing
  when it gets around to them: an LALR(1) parser's lookahead means a rule's
  action can run after later tokens have already been shifted, by which
  point a naive "whatever is currently pending" read would silently
  attach a comment to the wrong node. Recording \<open>(start position,
  comments)\<close> pairs in an association list keyed on the token's own
  \<open>Position.T\<close> (an \<open>eqtype\<close>) as each token is produced, and looking the
  entry back up by that same position when the grammar later builds a
  \<^verbatim>\<open>nodeInfo\<close> from it, keeps the attachment correct regardless of
  lookahead.
\<close>

text\<open>
  \<^bold>\<open>Re-entrancy.\<close> Everything the lexer and the grammar actions remember \<^emph>\<open>during
  one parse\<close> - the pending and attached comments, the antiquotation scanner, the
  typedef names seen so far - lives in one state object (\<^verbatim>\<open>C11_State\<close>), created
  for the parse and handed to the lexer (ML-Lex's \<open>%arg\<close>) and the parser
  (ML-Yacc's \<open>%arg\<close>) by \<open>ml_lex_yacc_state\<close>, the re-entrant \<open>ml_lex_yacc\<close>. Nothing is shared
  between parses, so any number can run at once. (An earlier version kept this
  data in process-wide variables, which two simultaneous parses corrupted; two
  techniques that look like fixes - \<^verbatim>\<open>Thread_Data\<close> variables, plain
  \<^verbatim>\<open>Unsynchronized.ref\<close>s - had been ruled out, because the generated lexer's
  token production does not reliably stay on one OS thread, so per-thread state
  silently loses what must survive from one token to the next. An object passed
  explicitly does not depend on the thread.)

  The one thing that is \<^emph>\<open>meant\<close> to outlive a parse is the set of typedef names:
  once a \<open>typedef\<close> has been parsed, its name stays a type name for the rest of
  the session. It is kept in \<^verbatim>\<open>C11_Typedefs\<close>; a parse starts from a copy of that
  set, adds to its own copy as its \<open>typedef\<close> declarations are reduced, and
  \<^verbatim>\<open>C11_Parse\<close> merges the copy back only when the parse is \<^emph>\<open>accepted\<close>. This also
  replaces the former \<open>snapshot\<close>/\<open>restore\<close> workaround for error recovery (whose
  discarded trial reductions used to register names that were never really
  declared): a parse that fails never merges anything.
\<close>
ML\<open>
(* The typedef names declared so far in this session - the only cross-parse
   state. A parse works on its own copy (see "C11_State") and "commit"s it when
   accepted. *)
structure C11_Typedefs = struct
  val names : string list Synchronized.var =
    Synchronized.var "C11_Typedefs.names" []

  fun snapshot () = Synchronized.value names

  fun commit (ns : string list) =
    Synchronized.change names (fn old =>
      fold (fn n => fn acc => if member (op =) acc n then acc else n :: acc) ns
        old)
end

(* Everything one parse remembers; see the text above.
     base        - the library's own part: source, context, position table
     pending     - comments lexed since the previous real token
     attached    - the comments that have been attached to a token position
     antiq_*     - the antiquotation scanner (see the lexer): nesting depth of
                   the cartouche being skipped, which comment state ("/* */" or
                   "//") to return to, the most recent tag, the body text so
                   far and its start position
     typedefs    - the typedef names known to this parse (a copy, see
                   "C11_Typedefs") *)
structure C11_State = struct
  type comments = Position.T C_Ast.comment list

  type T = {base : Lex_yacc_state.T,
            pending : comments Unsynchronized.ref,
            attached : (Position.T * comments) list Unsynchronized.ref,
            antiq_depth : int Unsynchronized.ref,
            antiq_from_block : bool Unsynchronized.ref,
            antiq_tag : (string * C_Ast.navi list * int * Position.T)
              Unsynchronized.ref,
            antiq_buf : string list Unsynchronized.ref,
            antiq_start : Position.T Unsynchronized.ref,
            typedefs : string list Unsynchronized.ref}

  fun init ctxt source : T =
    {base = Lex_yacc_state.init ctxt source,
     pending = Unsynchronized.ref [],
     attached = Unsynchronized.ref [],
     antiq_depth = Unsynchronized.ref 0,
     antiq_from_block = Unsynchronized.ref true,
     antiq_tag = Unsynchronized.ref ("", [], 0, Position.none),
     antiq_buf = Unsynchronized.ref [],
     antiq_start = Unsynchronized.ref Position.none,
     typedefs = Unsynchronized.ref (C11_Typedefs.snapshot ())}

  (* Minimal "typedef name" lexer feedback, the classic mechanism a C grammar
     needs to disambiguate a bare identifier from a type name at lex time (e.g.
     "setjmp.h"'s "jmp_buf", "stdarg.h"'s "va_list" - see the "typedef" note in
     the header comment above): consulted by the lexer's own "IDENTIFIER" rule
     (below) to decide whether to emit "Tokens.IDENTIFIER" or
     "Tokens.TYPEDEF_NAME" for a given piece of text.

     "register_if_typedef" is called from "declaration"'s own second alternative
     (below), the *only* point where both the complete, already-fully-reduced
     "declaration_specifiers" (to check for "CTypedef") and the complete
     "init_declarator_list" (the names to register, if so) are simultaneously
     available as plain, local SML values.

     ML-Yacc's error recovery (mlyacc-polyml/mlyacc-lib/parser2.sml,
     "distanceParse") speculatively re-runs semantic actions for candidate token
     insertions/deletions and discards the losing candidates, so an action here
     can run for a parse that is rejected overall; as the names go into this
     parse's own copy, and the copy is merged into "C11_Typedefs" only for an
     accepted parse, such a trial cannot leak. It still does not guard the
     narrower case of a recovery trial inside a fragment that ultimately does
     parse successfully - not observed in practice. *)
  fun is_typedef (st : T) name = member (op =) (!(#typedefs st)) name

  fun register (st : T) name =
    if is_typedef st name then () else #typedefs st := name :: !(#typedefs st)

  fun register_if_typedef (st : T)
    (specs : Position.T C_Ast.cDeclarationSpecifier list)
        (entries : ((Position.T C_Ast.cDeclarator option * Position.T
                     C_Ast.cInitializer option) *
                    Position.T C_Ast.cExpression option) list) =
    let val is_td =
      List.exists
        (fn C_Ast.CStorageSpec (C_Ast.CTypedef _) => true | _ => false) specs
    in
      if is_td then
        List.app (fn
                  ((SOME (C_Ast.CDeclr
                          (SOME (C_Ast.Ident (name, _, _)), _, _, _, _)), _),
                            _) => register st name
                    | _ => ())
          entries
      else ()
    end

  fun commit (st : T) = C11_Typedefs.commit (!(#typedefs st))
end

(* The comments/antiquotations collected while lexing, attached to whichever
   real token follows (see the rationale in the text above). *)
structure C11_Comments = struct
  fun push (st : C11_State.T) c = #pending st := !(#pending st) @ [c]

  (* A fragment made up entirely of whitespace (a blank line between two
     pieces of real text, indentation, ...) carries no information worth
     keeping and is dropped rather than pushed - this also stops a comment
     consisting of nothing but blank lines from producing a spurious
     "attached" entry of all-whitespace Raw_txt. *)
  fun push_raw st (text, pos) =
    if List.all Char.isSpace (String.explode text) then ()
    else push st (C_Ast.Raw_txt [(text, pos)])

  fun push_antiquotation st tag navi level cartouche =
    push st (C_Ast.Antiquotation (tag, navi, level, cartouche))

  (* Called once per real token, at its start position: claims whatever
     comments/antiquotations have accumulated since the previous token. *)
  fun attach_pending (st : C11_State.T) (p : Position.T) =
    (case !(#pending st) of
       [] => ()
     | cs => (#pending st := []; #attached st := (p, cs) :: !(#attached st)))

  (* Looks up whatever comments were attached at exactly this position -
     "p" must be the *token's own* position, exactly as it was originally
     passed to "attach_pending" (an un-merged, single-point position), never
     a since-computed range: "Position.range_position (p, q)" builds a
     genuinely different Position.T value from "p" alone (a different
     end_offset), so looking *that* up would never find anything a real
     token was ever attached under.

     Deliberately non-destructive (no entry ever removed on a successful lookup)
     - and, importantly, for a *different* reason than it might seem: it is
     tempting to make this destructive to get "each comment dispatched exactly
     once" for free, on the reasoning that LALR reduces bottom-up, so the most
     deeply nested grammar rule sharing a leftmost position always claims first.
     That was tried and reverted: this grammar's leaf-level rules build their
     *own* nodeInfo too, for constructors the walk in C11_AnaEval.thy never
     inspects for antiquotations at all - e.g. "INT (CIntType (ndi INTleft))" in
     the "type_specifier" rule, which reduces (and so "claim"s) before the
     enclosing "declaration" rule's own "ndi2" call for the very same "CDecl" a
     "@tag ..." comment on a plain "int x;" is actually attached to. A
     destructive claim there means "CIntType" (never walked) silently steals and
     loses the comment, before the "CDecl" node that the whole
     antiquotation-evaluation redesign (see C11_AnaEval.thy) relies on ever sees
     it - not a rare case, but every ordinary declaration. More than one grammar
     action can legitimately want the exact same leftmost position, and LALR's
     bottom-up reduction order fixes which one runs first, not which one
     actually gets *walked* later - keeping this non-destructive means every
     node genuinely starting at "p" still sees the comment, whether or not the
     walk ever inspects it. "Exactly once dispatched" is instead enforced
     downstream, in C11_AnaEval.thy's "check_antiq", which tracks
     already-dispatched antiquotation values by equality (comments are built
     from strings/positions, both "eqtype"s) and skips a repeat - safe
     regardless of how many *walked* nodes end up seeing the same physical
     comment this way. *)
  fun claim (st : C11_State.T) (p : Position.T) : Position.T C_Ast.comment
    list =
    (case AList.lookup (op =) (!(#attached st)) p of
       NONE => []
     | SOME cs => cs)

  (* Builds the nodeInfo a grammar action actually reports for a node:
     "claimed_at" is always the node's own leftmost token's un-merged
     position (see "claim" above), while "report_pos" is the position/span
     actually stored in the resulting nodeInfo - typically the same position
     for a single-token node, but often a wider merged range for a
     multi-token one. Keeping the two separate is exactly what makes claiming
     correct regardless of how wide the node's own reported span is. *)
  fun mk_nodeInfo st (claimed_at : Position.T)
    (report_pos : Position.T) : Position.T C_Ast.nodeInfo =
    (case claim st claimed_at of
       [] => C_Ast.OnlyPos report_pos
     | cs => C_Ast.NodeInfo (cs, report_pos))
end
\<close>
SML_import \<open>structure C_Ast = struct open C_Ast end\<close>
SML_import \<open>structure C11_State = struct open C11_State end\<close>
SML_import \<open>structure C11_Comments = struct open C11_Comments end\<close>

ml_lex_yacc_state [verbose] "C11" where
lex_user_declarations\<open>
(* State kept for lexically recognizing "@tag \<open>...\<close>" antiquotations inside
   comments (see the ANTIQ state below): the nesting depth of the cartouche
   currently being skipped, and which comment state (block "/* */" or line
   "//") to return to once it closes. Plain "ref", not Isabelle_lex_yacc's
   own machinery, so it needs no qualification here. *)

(* The lexer's and the parser's argument is the per-parse state of "C11_State"
   (the lexer rules and the grammar actions call it "st"); "init" creates it,
   "base" is its part the library functions work on. *)
type arg = C11_State.T
fun init ctxt source : arg = C11_State.init ctxt source
fun base (st : arg) : Lex_yacc_state.T = #base st

fun gp (st : arg) yypos = Lex_yacc_state.get_pos (base st) yypos
fun report (st : arg) x = Lex_yacc_state.report_token (base st) x

fun antiq_depth (st : arg) = #antiq_depth st
fun antiq_from_block (st : arg) = #antiq_from_block st
fun antiq_tag (st : arg) = #antiq_tag st
fun antiq_buf (st : arg) = #antiq_buf st
fun antiq_start (st : arg) = #antiq_start st

(* Position handling for keyword tokens, following Pascal.thy's convention:
   report the token's full span under the given markup (Markup.keyword1 for
   C keywords, Markup.keyword2 for preprocessor directives) - carrying the
   literal spelling itself, not a fixed type name, as Pascal.thy does - so
   it is coloured and hoverable in the IDE, but hand the parser a single,
   zero-width position for the token, exactly as Pascal.thy's keyword case
   calls "v(p, p)" rather than "tok"'s "cons(p, p')". Unlike ordinary tokens
   (identifiers, numerals, operators, ...), where "tok"'s full start/end span
   is used unchanged, collapsing keyword positions this way avoids the
   position ranges of adjacent keyword and identifier tokens overlapping in
   the PIDE markup tree, where such overlaps are silently dropped - which
   otherwise suppressed keyword coloring intermittently. *)
fun kw_tok st markup (yypos, yytext, cons) =
    let
      val p = gp st yypos
      val _ = report st (yypos, String.size yytext, markup, yytext, "")
    in cons (p, p) end

(* Every real token claims whatever comments/antiquotations have piled up
   since the previous one (see C11_Comments, above), before the underlying
   "tok"/"tok_val"/"kw_tok" of YaccLib.thy computes and reports its own
   position - claiming at the token's own start ("get_pos yypos"), which is
   exactly the position the grammar will later see as this token's "left". *)
fun c11_tok st (yypos, yytext, markup, typ, sort, cons) =
    (C11_Comments.attach_pending st (gp st yypos);
     tok (base st) (yypos, yytext, markup, typ, sort, cons))

fun c11_tok_val st (yypos, yytext, markup, typ, sort, cons, value) =
    (C11_Comments.attach_pending st (gp st yypos);
     tok_val (base st) (yypos, yytext, markup, typ, sort, cons, value))

fun c11_kw_tok st markup (yypos, yytext, cons) =
    (C11_Comments.attach_pending st (gp st yypos);
     kw_tok st markup (yypos, yytext, cons))

(* Accumulate one fragment of raw comment text, tagged with its own span -
   mirrors "report_token"'s own start/end computation, since comment
   fragments never go through "tok"/"tok_val" themselves (they produce no
   token at all). *)
fun push_raw_fragment st (yypos, yytext) =
    C11_Comments.push_raw st
      (yytext, Position.range_position
       (gp st yypos, gp st (yypos + String.size yytext)))

(* Antiquotation state: the tag most recently seen ("@tag", or "@tag(N)"
   with an explicit level, or "@tag[navi]"/"@tag[navi](N)" with a navigation
   string too - see "parse_tag_navi_level" below), and the text of the
   cartouche body currently being scanned (accumulated fragment by fragment
   across possibly-nested "\<open>...\<close>", the same way the surrounding comment
   text itself is never assembled into one string up front - see the ANTIQ
   lexer rules below), together with that body's start position. The
   quoted-string body alternative ("@tag(N) \"...\"") needs none of this:
   since a quoted body cannot nest, it is matched, extracted, and pushed in
   one shot by a single lex rule/handler - see "antiq_tag_and_string_seen"
   below - without ever touching this state. *)

(* Maps one navigation-string character to its "C_Ast.navi" constructor -
   the lexer's own "{NAVI}*" = "[uUrd]*" regex already guarantees every
   character reaching this function is one of exactly these four, so no
   other case is reachable. *)
fun char_to_navi #"u" = C_Ast.up
  | char_to_navi #"U" = C_Ast.Up
  | char_to_navi #"r" = C_Ast.right
  | char_to_navi #"d" = C_Ast.down
  | char_to_navi c =
      (* Unreachable in practice - "{NAVI}*" = "[uUrd]*" is the only regex
         that ever calls this, and it cannot match anything else - "raise
         Fail", not Isabelle's own "error", since this sandboxed ML
         environment is not guaranteed to have "error" (Isabelle/Pure's,
         not Standard ML's) in scope; "raise Fail" is core Standard ML,
         always available. *)
      raise Fail ("invalid navigation character " ^ String.str c)

(* Splits the text matched after the leading "@" into the tag name, its
   optional bracketed navigation string ("foo" -> [], "foo[ur]" ->
   [right, down] naming the constructors in "C_Ast.navi" - not "u"/"r"; see
   "char_to_navi" - "foo[]" -> [] too, syntactically present but empty), and
   its optional parenthesized level ("foo" -> 0, "foo(3)"/"foo (3)" -> 3) -
   shared by the cartouche-body path ("antiq_tag_seen") and the
   quoted-string-body path ("antiq_tag_and_string_seen"), so both notations
   parse "@tag[navi](N)" identically. The lexer's own regex
   ("{L}{A}*({HWS}*\"[\"{NAVI}*\"]\")?({HWS}*\"(\"{D}+\")\")?") already
   guarantees this exact shape - name, then optionally "[navi]", then
   optionally "(level)", each optionally preceded by horizontal whitespace -
   so this just re-walks that same shape without needing to re-validate it. *)
fun parse_tag_navi_level text =
    let
      val trim =
        Substring.string o Substring.dropr Char.isSpace o Substring.full
      val after_at =
        Substring.dropl (fn c => c = #"@" orelse Char.isSpace c)
          (Substring.full text)
      val (name_ss, rest1) =
        Substring.splitl (fn c => Char.isAlphaNum c orelse c = #"_") after_at
      val rest1' = Substring.dropl Char.isSpace rest1
      val (navi, rest2) =
        if Substring.size rest1' > 0 andalso Substring.sub (rest1', 0) =
          #"[" then
          let
            val (navi_ss, after) =
              Substring.splitl (fn c => c <> #"]") (Substring.triml 1 rest1')
          in (map char_to_navi (String.explode (Substring.string navi_ss)),
              Substring.triml 1 after) end
        else ([], rest1')
      val rest2' = Substring.dropl Char.isSpace rest2
      val level =
        if Substring.size rest2' > 0 andalso Substring.sub (rest2', 0) =
          #"(" then
          let val (lvl_ss, _) =
            Substring.splitl (fn c => c <> #")") (Substring.triml 1 rest2')
          in valOf (Int.fromString (Substring.string lvl_ss)) end
        else 0
    in (trim (Substring.string name_ss), navi, level) end

(* "@tag(level)" with no cartouche/string body at all is a valid, complete
   antiquotation in its own right - the body defaults to the empty string,
   exactly like an omitted argument elsewhere. Since a body, when present,
   can be separated from its tag by other comment text (see "antiq_tag_seen"
   below and the ANTIQ rules further down - a body is claimed by whichever
   cartouche/string is next found, not necessarily an immediately adjacent
   one), the lexer cannot know at the point of matching a bare tag whether a
   body is still coming; "antiq_tag" instead stays "pending" until either a
   body is found (see "antiq_body_finish", which then clears it) or it is
   flushed here as empty-bodied - on seeing the *next* tag (so two
   consecutive bodyless tags each still produce their own antiquotation
   rather than the second one silently swallowing the first), and at every
   point a comment naturally ends (the "COMMENT"/"LCOMMENT" close rules
   below, and "eof" at the very end of this block) so a bodyless tag at the
   tail of a comment is not simply discarded the way it silently was
   before. The empty-string body's own "cartouche" position is the tag's
   own position - there is no text of its own to span. *)
fun antiq_flush_pending_tag st =
    let val (name, navi, level, pos) = !(antiq_tag st) in
      if name = "" then ()
      else
        (antiq_tag st := ("", [], 0, Position.none);
         C11_Comments.push_antiquotation
           st {tag = (name, pos)} navi {level = level} {cartouche = ("", pos)})
    end

fun antiq_tag_seen st (yypos, yytext) =
    let val (name, navi, level) = parse_tag_navi_level yytext
    in antiq_flush_pending_tag st; antiq_tag
      st := (name, navi, level, gp st yypos) end

fun antiq_body_start st yypos = antiq_start st := gp st yypos

fun antiq_body_push st text = antiq_buf st := text :: !(antiq_buf st)

fun antiq_body_finish st yypos =
    let
      val body_text = String.concat (rev (!(antiq_buf st)))
      val body_pos = Position.range_position (!(antiq_start st), gp st yypos)
      val (tag_text, navi, level, tag_pos) = !(antiq_tag st)
    in
      antiq_buf st := [];
      (* Clear the pending-tag marker now that its body has been found -
         otherwise a later "antiq_flush_pending_tag" (on the next tag, or at
         the comment's end) would wrongly re-push this same tag a second
         time, now with an empty body. *)
      antiq_tag st := ("", [], 0, Position.none);
      C11_Comments.push_antiquotation
        st {tag = (tag_text, tag_pos)} navi {level = level} {cartouche =
            (body_text, body_pos)}
    end

(* The quoted-string alternative to a cartouche body: unlike "\<open>...\<close>",
   a double-quoted string cannot nest, so the whole "@tag(N) \"...\""
   (tag, optional level, and body) is recognized and matched by a single
   lex rule (see the "ANTIQ" macro-free rule below reusing "ES", the
   existing C-string escape-sequence class, purely so an escaped quote
   "\"" inside the body does not end the match early) rather than needing
   a dedicated lexer sub-state the way the cartouche body does. Since the
   rule requires the quote to follow the tag/level with only horizontal
   whitespace between (no other character, no newline), it only ever
   matches a quote that is genuinely a body opener right after a tag -
   an unrelated quote elsewhere in the comment is untouched, falling
   through to ordinary raw-comment-text scanning as always. The body text
   is kept exactly as written between the quotes (no escape decoding),
   matching how the cartouche body is likewise stored raw. *)
fun antiq_tag_and_string_seen st (yypos, yytext) =
    let
      fun find_quote i = if String.sub (yytext, i) =
        #"\"" then i else find_quote (i + 1)
      val qpos = find_quote 0
      val (name, navi, level) =
        parse_tag_navi_level (String.substring (yytext, 0, qpos))
      val body_len = String.size yytext - qpos - 2
      val body_text = String.substring (yytext, qpos + 1, body_len)
      val body_start = yypos + qpos + 1
      val body_pos =
        Position.range_position
          (gp st body_start, gp st (body_start + body_len))
    in
      C11_Comments.push_antiquotation
        st {tag = (name, gp st yypos)} navi {level = level} {cartouche =
            (body_text, body_pos)}
    end

(* Overrides the default "fun eof () = Tokens.EOF(Position.none, Position.none)"
   that "Isabelle_lex_yacc.header ()" already places ahead of this block (see
   "lex_syms" in LexYacc.thy) - a later binding of the same name simply shadows
   the earlier one, standard ML, no conflict. Reaching end of input while
   "antiq_depth" is still nonzero means an antiquotation cartouche opened (see
   the "ANTIQ" state below) but never found its matching close-cartouche
   delimiter anywhere in the rest of the source: previously this was silently
   swallowed - the whole remainder of the file was consumed as antiquotation
   body text with no diagnostic at all - which is exactly the "unbounded"
   failure mode the framework's other lexical constructs avoid. "print_error"
   (already "open"ed via "header ()", exactly like "get_pos"/"report_token" used
   bare throughout this file) reports it precisely at the cartouche's own start
   ("antiq_start") rather than at some unrelated, much later position.
   Deliberately narrow: a plain, well-formed cartouche body may itself
   legitimately contain "*/" or any other text that would be special outside a
   cartouche - only genuine end-of-input, not any particular character sequence
   seen while still inside one, is treated as a sign of a malformed
   antiquotation. When no cartouche is left open, this also flushes any
   still-pending bodyless tag (see "antiq_flush_pending_tag") - the same flush
   the COMMENT/LCOMMENT close rules below perform, needed here too for a
   "//"-comment's trailing bodyless tag when the source ends without a final
   newline. *)
fun eof (st : arg) =
    let
      val _ =
        if !(antiq_depth st) > 0
        then print_error (base st)
          (("Unterminated antiquotation body: no matching closing cartouche " ^
            "before the end of input"),
                                    !(antiq_start st), !(antiq_start st))
        else antiq_flush_pending_tag st
    in Tokens.EOF (Position.none, Position.none) end
\<close>
lex_definitions\<open>
O=[0-7];
D=[0-9];
NZ=[1-9];
L=[A-Za-z_];
A=[A-Za-z_0-9];
H=[a-fA-F0-9];
HP=(0[xX]);
E=([eE][+-]?{D}+);
P=([pP][+-]?{D}+);
FS=(f|F|l|L);
IS=(((u|U)(l|L|ll|LL)?)|((l|L|ll|LL)(u|U)?));
CP=(u|U|L);
SP=(u8|u|U|L);
ES=(\\(['"?\\abfnrtv]|{O}{1,3}|x{H}+));
WS=[\ \t\r\n\011\012];
HWS=[\ \t\011\012];
NAVI=[uUrd];
ATAG={HWS}*{L}{A}*({HWS}*"["{NAVI}*"]")?({HWS}*"("{D}+")")?;
OPENCART=\\\<open>;
CLOSECART=\\\<close>;
%s COMMENT INCLUDE LCOMMENT ANTIQ DEFINE;
\<close>
lex_rules\<open>
<INITIAL>"/*"                       => (YYBEGIN COMMENT; continue ());
<INITIAL>"//"
        => (antiq_from_block st := false;
            YYBEGIN LCOMMENT;
            continue ());

<INITIAL>"#"{HWS}*"include"
        => (YYBEGIN INCLUDE;
            c11_kw_tok st Markup.keyword2 (yypos, yytext, Tokens.INCLUDE));
<INCLUDE>{HWS}+                     => (continue ());
<INCLUDE>"<"[^>\n]*">"
        => (YYBEGIN INITIAL;
            c11_tok_val st
              (yypos, yytext, Markup.string, "HEADER_NAME", "",
               Tokens.HEADER_NAME, yytext));
<INCLUDE>["][^"\n]*["]
        => (YYBEGIN INITIAL;
            c11_tok_val st
              (yypos, yytext, Markup.string, "HEADER_NAME", "",
               Tokens.HEADER_NAME, yytext));
<INCLUDE>\n                         => (YYBEGIN INITIAL; continue ());
<INCLUDE>.                          => (YYBEGIN INITIAL; continue ());

<INITIAL>"#"{HWS}*"define"
        => (YYBEGIN DEFINE;
            c11_kw_tok st Markup.keyword2 (yypos, yytext, Tokens.DEFINE));

<DEFINE>{HWS}+                      => (continue ());
<DEFINE>{L}{A}*"("
        => (YYBEGIN INITIAL;
            let
              val name = String.substring (yytext, 0, String.size yytext - 1)
            in
              c11_tok_val st (yypos, name, Markup.free, "IDENTIFIER", "",
                              Tokens.DEFINE_LPAREN, name)
            end);
<DEFINE>{L}{A}*
        => (YYBEGIN INITIAL;
            if C11_State.is_typedef st yytext
              then c11_tok_val st
                (yypos, yytext, Markup.free, "TYPEDEF_NAME", "",
                 Tokens.TYPEDEF_NAME, yytext)
                   else c11_tok_val st
                     (yypos, yytext, Markup.free, "IDENTIFIER", "",
                      Tokens.IDENTIFIER, yytext));

<INITIAL>"#"{HWS}*"ifndef"
        => (c11_kw_tok st Markup.keyword2 (yypos, yytext, Tokens.IFNDEF));
<INITIAL>"#"{HWS}*"ifdef"
        => (c11_kw_tok st Markup.keyword2 (yypos, yytext, Tokens.IFDEF));
<INITIAL>"#"{HWS}*"else"
        => (c11_kw_tok st Markup.keyword2 (yypos, yytext, Tokens.PP_ELSE));
<INITIAL>"#"{HWS}*"endif"
        => (c11_kw_tok st Markup.keyword2 (yypos, yytext, Tokens.ENDIF));

<INITIAL>"auto"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.AUTO));
<INITIAL>"break"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.BREAK));
<INITIAL>"case"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.CASE));
<INITIAL>"char"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.CHAR));
<INITIAL>"const"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.CONST));
<INITIAL>"continue"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.CONTINUE));
<INITIAL>"default"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.DEFAULT));
<INITIAL>"do"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.DO));
<INITIAL>"double"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.DOUBLE));
<INITIAL>"else"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.ELSE));
<INITIAL>"enum"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.ENUM));
<INITIAL>"extern"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.EXTERN));
<INITIAL>"float"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.FLOAT));
<INITIAL>"for"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.FOR));
<INITIAL>"goto"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.GOTO));
<INITIAL>"if"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.IF));
<INITIAL>"inline"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.INLINE));
<INITIAL>"int"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.INT));
<INITIAL>"long"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.LONG));
<INITIAL>"register"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.REGISTER));
<INITIAL>"restrict"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.RESTRICT));
<INITIAL>"return"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.RETURN));
<INITIAL>"short"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.SHORT));
<INITIAL>"signed"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.SIGNED));
<INITIAL>"sizeof"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.SIZEOF));
<INITIAL>"static"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.STATIC));
<INITIAL>"struct"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.STRUCT));
<INITIAL>"switch"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.SWITCH));
<INITIAL>"typedef"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.TYPEDEF));
<INITIAL>"union"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.UNION));
<INITIAL>"unsigned"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.UNSIGNED));
<INITIAL>"void"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.VOID));
<INITIAL>"volatile"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.VOLATILE));
<INITIAL>"while"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.WHILE));
<INITIAL>"_Alignas"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.ALIGNAS));
<INITIAL>"_Alignof"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.ALIGNOF));
<INITIAL>"_Atomic"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.ATOMIC));
<INITIAL>"_Bool"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.BOOL));
<INITIAL>"_Complex"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.COMPLEX));
<INITIAL>"_Generic"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.GENERIC));
<INITIAL>"_Imaginary"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.IMAGINARY));
<INITIAL>"_Noreturn"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.NORETURN));
<INITIAL>"_Static_assert"
        => (c11_kw_tok st Markup.keyword1
            (yypos, yytext, Tokens.STATIC_ASSERT));
<INITIAL>"_Thread_local"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.THREAD_LOCAL));
<INITIAL>"__func__"
        => (c11_kw_tok st Markup.keyword1 (yypos, yytext, Tokens.FUNC_NAME));

<INITIAL>{L}{A}*
        => (if C11_State.is_typedef st yytext
            then c11_tok_val st
              (yypos, yytext, Markup.free, "TYPEDEF_NAME", "",
               Tokens.TYPEDEF_NAME, yytext)
                 else c11_tok_val st
                   (yypos, yytext, Markup.free, "IDENTIFIER", "",
                    Tokens.IDENTIFIER, yytext));

<INITIAL>{HP}{H}+{IS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "I_CONSTANT", "",
             Tokens.I_CONSTANT, yytext));
<INITIAL>{NZ}{D}*{IS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "I_CONSTANT", "",
             Tokens.I_CONSTANT, yytext));
<INITIAL>"0"{O}*{IS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "I_CONSTANT", "",
             Tokens.I_CONSTANT, yytext));
<INITIAL>{CP}?'([^'\\\n]|{ES})+'
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "I_CONSTANT", "",
             Tokens.I_CONSTANT, yytext));

<INITIAL>{D}+{E}{FS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "F_CONSTANT", "",
             Tokens.F_CONSTANT, yytext));
<INITIAL>{D}*"."{D}+{E}?{FS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "F_CONSTANT", "",
             Tokens.F_CONSTANT, yytext));
<INITIAL>{D}+"."{E}?{FS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "F_CONSTANT", "",
             Tokens.F_CONSTANT, yytext));
<INITIAL>{HP}{H}+{P}{FS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "F_CONSTANT", "",
             Tokens.F_CONSTANT, yytext));
<INITIAL>{HP}{H}*"."{H}+{P}{FS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "F_CONSTANT", "",
             Tokens.F_CONSTANT, yytext));
<INITIAL>{HP}{H}+"."{P}{FS}?
        => (c11_tok_val st
            (yypos, yytext, Markup.numeral, "F_CONSTANT", "",
             Tokens.F_CONSTANT, yytext));

<INITIAL>({SP}?["]([^"\\\n]|{ES})*["]{WS}*)+
        => (c11_tok_val st
            (yypos, yytext, Markup.string, "STRING_LITERAL", "",
             Tokens.STRING_LITERAL, yytext));

<INITIAL>"..."
        => (c11_tok st
            (yypos, yytext, Markup.operator, "ELLIPSIS", "", Tokens.ELLIPSIS));
<INITIAL>">>="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "RIGHT_ASSIGN", "",
             Tokens.RIGHT_ASSIGN));
<INITIAL>"<<="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "LEFT_ASSIGN", "",
             Tokens.LEFT_ASSIGN));
<INITIAL>"+="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "ADD_ASSIGN", "",
             Tokens.ADD_ASSIGN));
<INITIAL>"-="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "SUB_ASSIGN", "",
             Tokens.SUB_ASSIGN));
<INITIAL>"*="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "MUL_ASSIGN", "",
             Tokens.MUL_ASSIGN));
<INITIAL>"/="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "DIV_ASSIGN", "",
             Tokens.DIV_ASSIGN));
<INITIAL>"%="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "MOD_ASSIGN", "",
             Tokens.MOD_ASSIGN));
<INITIAL>"&="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "AND_ASSIGN", "",
             Tokens.AND_ASSIGN));
<INITIAL>"^="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "XOR_ASSIGN", "",
             Tokens.XOR_ASSIGN));
<INITIAL>"|="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "OR_ASSIGN", "",
             Tokens.OR_ASSIGN));
<INITIAL>">>"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "RIGHT_OP", "", Tokens.RIGHT_OP));
<INITIAL>"<<"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "LEFT_OP", "", Tokens.LEFT_OP));
<INITIAL>"++"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "INC_OP", "", Tokens.INC_OP));
<INITIAL>"--"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "DEC_OP", "", Tokens.DEC_OP));
<INITIAL>"->"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "PTR_OP", "", Tokens.PTR_OP));
<INITIAL>"&&"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "AND_OP", "", Tokens.AND_OP));
<INITIAL>"||"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "OR_OP", "", Tokens.OR_OP));
<INITIAL>"<="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "LE_OP", "", Tokens.LE_OP));
<INITIAL>">="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "GE_OP", "", Tokens.GE_OP));
<INITIAL>"=="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "EQ_OP", "", Tokens.EQ_OP));
<INITIAL>"!="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "NE_OP", "", Tokens.NE_OP));

<INITIAL>";"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "SEMI", "", Tokens.SEMI));
<INITIAL>("{"|"<%")
        => (c11_tok st
            (yypos, yytext, Markup.operator, "LBRACE", "", Tokens.LBRACE));
<INITIAL>("}"|"%>")
        => (c11_tok st
            (yypos, yytext, Markup.operator, "RBRACE", "", Tokens.RBRACE));
<INITIAL>","
        => (c11_tok st
            (yypos, yytext, Markup.operator, "COMMA", "", Tokens.COMMA));
<INITIAL>":"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "COLON", "", Tokens.COLON));
<INITIAL>"="
        => (c11_tok st
            (yypos, yytext, Markup.operator, "ASSIGN", "", Tokens.ASSIGN));
<INITIAL>"("
        => (c11_tok st
            (yypos, yytext, Markup.operator, "LPAREN", "", Tokens.LPAREN));
<INITIAL>")"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "RPAREN", "", Tokens.RPAREN));
<INITIAL>("["|"<:")
        => (c11_tok st
            (yypos, yytext, Markup.operator, "LBRACKET", "", Tokens.LBRACKET));
<INITIAL>("]"|":>")
        => (c11_tok st
            (yypos, yytext, Markup.operator, "RBRACKET", "", Tokens.RBRACKET));
<INITIAL>"."
        => (c11_tok st (yypos, yytext, Markup.operator, "DOT", "", Tokens.DOT));
<INITIAL>"&"
        => (c11_tok st (yypos, yytext, Markup.operator, "AMP", "", Tokens.AMP));
<INITIAL>"!"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "BANG", "", Tokens.BANG));
<INITIAL>"~"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "TILDE", "", Tokens.TILDE));
<INITIAL>"-"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "MINUS", "", Tokens.MINUS));
<INITIAL>"+"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "PLUS", "", Tokens.PLUS));
<INITIAL>"*"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "STAR", "", Tokens.STAR));
<INITIAL>"/"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "SLASH", "", Tokens.SLASH));
<INITIAL>"%"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "PERCENT", "", Tokens.PERCENT));
<INITIAL>"<"
        => (c11_tok st (yypos, yytext, Markup.operator, "LT", "", Tokens.LT));
<INITIAL>">"
        => (c11_tok st (yypos, yytext, Markup.operator, "GT", "", Tokens.GT));
<INITIAL>"^"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "CARET", "", Tokens.CARET));
<INITIAL>"|"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "PIPE", "", Tokens.PIPE));
<INITIAL>"?"
        => (c11_tok st
            (yypos, yytext, Markup.operator, "QUESTION", "", Tokens.QUESTION));

<INITIAL>{WS}+                      => (continue ());
<INITIAL>.                          => (continue ());

<COMMENT>[^*@\\\n]+
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<COMMENT>\n+
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<COMMENT>"*"+[^*/@\\\n]*
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<COMMENT>"*"+"/"
        => (antiq_flush_pending_tag st;
            YYBEGIN INITIAL;
            continue ());

<COMMENT>"@"{ATAG}{HWS}*["]([^"\\\n]|{ES})*["]
        => (report st
            (yypos, String.size yytext, Markup.antiquote,
             "C antiquotation tag+body", "");
            antiq_tag_and_string_seen st (yypos, yytext);
            continue ());
<COMMENT>"@"{ATAG}
        => (report st
            (yypos, String.size yytext, Markup.antiquote,
             "C antiquotation tag", "");
            antiq_tag_seen st (yypos, yytext);
            continue ());
<COMMENT>"@"
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<COMMENT>"\\"
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<COMMENT>{OPENCART}
        => (report st
            (yypos, String.size yytext, Markup.cartouche,
             "C antiquotation body", "");
            antiq_depth st := 1;
            antiq_from_block st := true;
            antiq_body_start st (yypos + String.size yytext);
            YYBEGIN ANTIQ;
            continue ());

<LCOMMENT>[^@\\\n]+
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<LCOMMENT>"@"{ATAG}{HWS}*["]([^"\\\n]|{ES})*["]
        => (report st
            (yypos, String.size yytext, Markup.antiquote,
             "C antiquotation tag+body", "");
            antiq_tag_and_string_seen st (yypos, yytext);
            continue ());
<LCOMMENT>"@"{ATAG}
        => (report st
            (yypos, String.size yytext, Markup.antiquote,
             "C antiquotation tag", "");
            antiq_tag_seen st (yypos, yytext);
            continue ());
<LCOMMENT>"@"
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<LCOMMENT>"\\"
        => (push_raw_fragment st (yypos, yytext);
            continue ());
<LCOMMENT>{OPENCART}
        => (report st
            (yypos, String.size yytext, Markup.cartouche,
             "C antiquotation body", "");
            antiq_depth st := 1;
            antiq_from_block st := false;
            antiq_body_start st (yypos + String.size yytext);
            YYBEGIN ANTIQ;
            continue ());
<LCOMMENT>\n
        => (antiq_flush_pending_tag st;
            YYBEGIN INITIAL;
            continue ());

<ANTIQ>[^\\\n]+                     => (antiq_body_push st yytext; continue ());
<ANTIQ>\n+                          => (antiq_body_push st yytext; continue ());
<ANTIQ>"\\"                         => (antiq_body_push st yytext; continue ());
<ANTIQ>{OPENCART}
        => (antiq_depth st := !(antiq_depth st) + 1;
            antiq_body_push st yytext;
            continue ());
<ANTIQ>{CLOSECART}
        => (antiq_depth st := !(antiq_depth st) - 1;
            if !(antiq_depth st) = 0
              then (antiq_body_finish st
                    yypos; (if !(antiq_from_block st) then YYBEGIN COMMENT
                            else YYBEGIN LCOMMENT); continue ())
                              else (antiq_body_push st yytext; continue ()));
\<close>
and yacc_user_declarations\<open>
open C_Ast

(* --- Literal parsing helpers -------------------------------------------
   Deliberately modest, not a full C11 constant-literal decoder: covers the
   common cases (decimal/hex/octal integers, the usual u/l/ll suffixes,
   float literals kept verbatim since CFloat already wants the raw text,
   and the ordinary backslash escapes in char/string literals). Anything
   past that (unusual escape forms, exotic suffix combinations) falls back
   to a safe default rather than raising, since this is a syntax-directed
   translation, not a validator. *)

fun strip_int_suffix s =
  Substring.string (Substring.dropr
    (fn c => c = #"u" orelse c = #"U" orelse c = #"l" orelse c = #"L")
      (Substring.full s))

fun opt_int NONE = 0
  | opt_int (SOME n) = n

fun parse_c_int_repr (core : string) : int * cIntRepr =
  if String.isPrefix "0x" core orelse String.isPrefix "0X" core
  then (opt_int (StringCvt.scanString (Int.scan StringCvt.HEX) core), HexRepr)
  else if core <> "" andalso String.sub (core, 0) = #"0" andalso size core > 1
  then (opt_int (StringCvt.scanString (Int.scan StringCvt.OCT) core), OctalRepr)
  else (opt_int (Int.fromString core), DecRepr)

(* Bit-encoding of cIntFlag into "cIntFlag flags" (= "Flags of int"): no
   encoder survived c11_ast.ML's own pruning of the generic HOL flag-set
   machinery, so this is a fresh, self-contained convention (bit 0
   unsigned, bit 1 long, bit 2 long long, bit 3 imaginary) - nothing
   downstream currently decodes these bits, so any consistent convention
   is equally valid. *)
fun parse_c_int_flags (s : string) : cIntFlag flags =
  let
    val u = String.isSubstring "u" s orelse String.isSubstring "U" s
    val ll = String.isSubstring "ll" s orelse String.isSubstring "LL" s
    val l = (String.isSubstring "l" s orelse String.isSubstring "L" s)
      andalso not ll
  in
    Flags ((if u then 1 else 0) + (if l then 2 else 0) + (if ll then 4 else 0))
  end

fun parse_c_integer (text : string) : cInteger =
  let
    val core = strip_int_suffix text
    val (n, repr) = parse_c_int_repr core
  in CInteger (n, repr, parse_c_int_flags text) end

fun unescape_c (s : string) : string =
  let
    fun go [] acc = rev acc
      | go (#"\\" :: #"n" :: cs) acc = go cs (#"\n" :: acc)
      | go (#"\\" :: #"t" :: cs) acc = go cs (#"\t" :: acc)
      | go (#"\\" :: #"r" :: cs) acc = go cs (#"\r" :: acc)
      | go (#"\\" :: #"0" :: cs) acc = go cs (#"\000" :: acc)
      | go (#"\\" :: #"\\" :: cs) acc = go cs (#"\\" :: acc)
      | go (#"\\" :: #"'" :: cs) acc = go cs (#"'" :: acc)
      | go (#"\\" :: #"\"" :: cs) acc = go cs (#"\"" :: acc)
      | go (#"\\" :: c :: cs) acc = go cs (c :: acc)
      | go (c :: cs) acc = go cs (c :: acc)
  in String.implode (go (String.explode s) []) end

(* Strips an optional wide-prefix (u/U/L) and the surrounding quotes. *)
fun strip_quotes quote (s : string) =
  let
    val s = Substring.full s
    val s = Substring.dropl (fn c => c <> quote) s (* drop any prefix letters *)
    val s = Substring.slice (s, 1, SOME (Substring.size s - 2))
  in Substring.string s end

fun parse_c_char (text : string) : cChar =
  let
    val is_wide = String.size text > 0 andalso String.sub (text, 0) <> #"'"
    val inner = unescape_c (strip_quotes #"'" text)
  in
    case String.explode inner of
      [c] => CChar (c, is_wide)
    | cs => CChars (cs, is_wide)
  end

fun const_of_i_constant (text, ndI) =
  if String.isSubstring "'" text
  then CCharConst (parse_c_char text, ndI)
  else CIntConst (parse_c_integer text, ndI)

fun parse_c_string (text : string) : cString =
  let val is_wide = String.size text > 0 andalso String.sub (text, 0) <> #"\""
  in CString (unescape_c (strip_quotes #"\"" text), is_wide) end

fun strLit_to_constant (CStrLit (s, ndI)) = CStrConst (s, ndI)

(* --- Declarator assembly -------------------------------------------------
   direct_declarator's value is (base identifier option, derived-declarator
   suffix list collected so far); each array/function suffix rule appends
   its own "cDerivedDeclarator" to that list. A "(declarator)" base splices
   in the inner declarator's own derived-declarator list directly. Known,
   deliberate simplification: a parenthesized declarator that itself has a
   pointer prefix AND further suffixes attached outside the parens (e.g. a
   pointer-to-array-of-10-ints declarator written with the star inside the
   parens and the array bound outside) does not get fully correct
   suffix-binding precedence -
   the rare case a from-scratch C declarator grammar is famous for - since
   getting that exactly right needs a genuine closure-based "declarator
   inversion" (as in language-c's own Parser.y), out of scope for this
   pass. Every other shape (plain identifiers, pointers, simple arrays,
   simple function declarators, ordinary nesting) is unaffected. *)

fun mk_declarator (ident_opt, derived, str_lit_opt, attrs, ndI) =
  CDeclr (ident_opt, derived, str_lit_opt, attrs, ndI)

(* type_name / parameter_declaration / struct member: wrap a
   specifier-qualifier list plus an optional declarator/abstract-declarator
   into the "cDeclaration" shape everywhere else in c11_ast.ML already
   expects for this ("val cSizeofType : ... -> 'a cExpression" etc. all
   take a plain "'a cDeclaration"). *)
fun mk_type_decl (specs, declr_opt, ndI) =
  CDecl (specs, [((declr_opt, NONE), NONE)], ndI)

fun ident_of_declr (CDeclr (io, _, _, _, _)) = io

exception Parse_gap of string

fun ndi st p = C11_Comments.mk_nodeInfo st p p
fun ndi2 st (p1, p2) =
  C11_Comments.mk_nodeInfo st p1 (Position.range_position (p1, p2))
\<close>
yacc_definitions\<open>
%eop EOF
%arg (st) : C11_State.T
%pure
%noshift EOF

%term
        IDENTIFIER of string | I_CONSTANT of string | F_CONSTANT of string
          | STRING_LITERAL of string | FUNC_NAME | SIZEOF |
        INCLUDE | HEADER_NAME of string | DEFINE | DEFINE_LPAREN of string
          | IFDEF | IFNDEF | PP_ELSE | ENDIF |
        PTR_OP | INC_OP | DEC_OP | LEFT_OP | RIGHT_OP | LE_OP | GE_OP | EQ_OP
          | NE_OP |
        AND_OP | OR_OP | MUL_ASSIGN | DIV_ASSIGN | MOD_ASSIGN | ADD_ASSIGN |
        SUB_ASSIGN | LEFT_ASSIGN | RIGHT_ASSIGN | AND_ASSIGN |
        XOR_ASSIGN | OR_ASSIGN |
        TYPEDEF_NAME of string | ENUMERATION_CONSTANT |
        TYPEDEF | EXTERN | STATIC | AUTO | REGISTER | INLINE |
        CONST | RESTRICT | VOLATILE |
        BOOL | CHAR | SHORT | INT | LONG | SIGNED | UNSIGNED | FLOAT | DOUBLE
          | VOID |
        COMPLEX | IMAGINARY |
        STRUCT | UNION | ENUM | ELLIPSIS |
        CASE | DEFAULT | IF | ELSE | SWITCH | WHILE | DO | FOR | GOTO
          | CONTINUE | BREAK | RETURN |
        ALIGNAS | ALIGNOF | ATOMIC | GENERIC | NORETURN | STATIC_ASSERT
          | THREAD_LOCAL |
        LPAREN | RPAREN | LBRACKET | RBRACKET | LBRACE | RBRACE |
        COMMA | DOT | COLON | SEMI | ASSIGN |
        STAR | AMP | PLUS | MINUS | TILDE | BANG |
        LT | GT | CARET | PIPE | QUESTION | PERCENT | SLASH |
        EOF

%nonterm
        primary_expression of Position.T cExpression | constant
          of Position.T cConstant |
        enumeration_constant of Position.T ident | string
          of Position.T cStringLiteral |
        generic_selection of Position.T cExpression |
        generic_assoc_list
          of (Position.T cDeclaration option * Position.T cExpression) list |
        generic_association
          of Position.T cDeclaration option * Position.T cExpression |
        postfix_expression of Position.T cExpression |
        argument_expression_list of Position.T cExpression list |
        unary_expression of Position.T cExpression | unary_operator
          of cUnaryOp |
        cast_expression of Position.T cExpression |
        multiplicative_expression of Position.T cExpression
          | additive_expression of Position.T cExpression |
        shift_expression of Position.T cExpression | relational_expression
          of Position.T cExpression |
        equality_expression of Position.T cExpression | and_expression
          of Position.T cExpression |
        exclusive_or_expression of Position.T cExpression
          | inclusive_or_expression of Position.T cExpression |
        logical_and_expression of Position.T cExpression
          | logical_or_expression of Position.T cExpression |
        conditional_expression of Position.T cExpression
          | assignment_expression of Position.T cExpression |
        assignment_operator of cAssignOp | expression
          of Position.T cExpression |
        constant_expression of Position.T cExpression | declaration
          of Position.T cDeclaration |
        declaration_specifiers of Position.T cDeclarationSpecifier list |
        init_declarator_list
          of ((Position.T cDeclarator option * Position.T cInitializer
               option) * Position.T cExpression option) list |
        init_declarator
          of (Position.T cDeclarator option * Position.T cInitializer
              option) * Position.T cExpression option |
        storage_class_specifier of Position.T cStorageSpecifier |
        type_specifier of Position.T cTypeSpecifier | struct_or_union_specifier
          of Position.T cTypeSpecifier |
        struct_or_union of cStructTag | struct_declaration_list
          of Position.T cDeclaration list |
        struct_declaration of Position.T cDeclaration |
        specifier_qualifier_list of Position.T cDeclarationSpecifier list |
        struct_declarator_list
          of ((Position.T cDeclarator option * Position.T cInitializer
               option) * Position.T cExpression option) list |
        struct_declarator
          of (Position.T cDeclarator option * Position.T cInitializer
              option) * Position.T cExpression option |
        enum_specifier of Position.T cTypeSpecifier |
        enumerator_list
          of (Position.T ident * Position.T cExpression option) list |
        enumerator of Position.T ident * Position.T cExpression option |
        atomic_type_specifier of Position.T cTypeSpecifier |
        type_qualifier of Position.T cTypeQualifier | function_specifier
          of Position.T cFunctionSpecifier |
        alignment_specifier of Position.T cAlignmentSpecifier | declarator
          of Position.T cDeclarator |
        direct_declarator
          of Position.T ident option * Position.T cDerivedDeclarator list |
        pointer of Position.T cDerivedDeclarator list |
        type_qualifier_list of Position.T cTypeQualifier list |
        parameter_type_list of Position.T cDeclaration list * bool |
        parameter_list of Position.T cDeclaration list | parameter_declaration
          of Position.T cDeclaration |
        identifier_list of Position.T ident list | type_name
          of Position.T cDeclaration |
        abstract_declarator of Position.T cDeclarator |
        direct_abstract_declarator of Position.T cDerivedDeclarator list |
        initializer of Position.T cInitializer |
        initializer_list
          of (Position.T cPartDesignator list * Position.T cInitializer) list |
        designation of Position.T cPartDesignator list | designator_list
          of Position.T cPartDesignator list |
        designator of Position.T cPartDesignator | static_assert_declaration
          of Position.T cDeclaration |
        statement of Position.T cStatement | labeled_statement
          of Position.T cStatement |
        compound_statement of Position.T cStatement | block_item_list
          of Position.T cCompoundBlockItem list |
        block_item of Position.T cCompoundBlockItem | expression_statement
          of Position.T cStatement |
        selection_statement of Position.T cStatement | iteration_statement
          of Position.T cStatement |
        jump_statement of Position.T cStatement | translation_unit
          of Position.T cExternalDeclaration list |
        external_declaration of Position.T cExternalDeclaration option |
        function_definition of Position.T cFunctionDef |
        declaration_list of Position.T cDeclaration list | preproc_directive
          of Position.T cPreprocDirective |
        external_declaration_list of Position.T cExternalDeclaration list |
        start_rule of Position.T root option
\<close>
yacc_rules\<open>
start_rule: 
        IDENTIFIER    (SOME (Id (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft))))
|       expression    (SOME (Expr expression))
|       statement     (SOME (Stmt statement))
|       translation_unit    
              (SOME (Units [CTranslUnit (translation_unit, 
                                          ndi2 st (translation_unitleft, 
                                                translation_unitright))]))

primary_expression: 
        IDENTIFIER    (CVar
                       (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
                        ndi st IDENTIFIERleft))
|       constant      (CConst constant)
|       string        (CConst (strLit_to_constant string))
|       LPAREN expression RPAREN    (expression)
|       generic_selection           (generic_selection)

constant: 
        I_CONSTANT           (const_of_i_constant
                              (I_CONSTANT, ndi st I_CONSTANTleft))
|       F_CONSTANT           (CFloatConst
                              (CFloat F_CONSTANT, ndi st F_CONSTANTleft))
|       ENUMERATION_CONSTANT    (CIntConst (CInteger (0, DecRepr, Flags 0), 
                                     ndi st ENUMERATION_CONSTANTleft))

enumeration_constant: IDENTIFIER     (Ident
                                      (IDENTIFIER, 0, ndi st IDENTIFIERleft))

string: STRING_LITERAL    (CStrLit
                           (parse_c_string STRING_LITERAL,
                            ndi st STRING_LITERALleft))
|       FUNC_NAME         (CStrLit
                           (CString ("__func__", false), ndi st FUNC_NAMEleft))

generic_selection: 
        GENERIC LPAREN assignment_expression COMMA generic_assoc_list RPAREN    
                  (CGenericSelection
                   (assignment_expression, generic_assoc_list, 
                                       ndi2 st (GENERICleft, RPARENright)))

generic_assoc_list: generic_association                ([generic_association])
|       generic_assoc_list COMMA
    generic_association   (generic_assoc_list @ [generic_association])

generic_association: 
        type_name COLON
          assignment_expression    (SOME type_name, assignment_expression)
|       DEFAULT COLON assignment_expression      (NONE, assignment_expression)

postfix_expression: 
        primary_expression    (primary_expression)
|       postfix_expression LBRACKET expression RBRACKET    
                      (CIndex (postfix_expression, expression, 
                                ndi2 st (postfix_expressionleft,
                                         RBRACKETright)))
|       postfix_expression LPAREN RPAREN    
                      (CCall (postfix_expression, [], 
                                ndi2 st (postfix_expressionleft, RPARENright)))
|       postfix_expression LPAREN argument_expression_list RPAREN    
                      (CCall (postfix_expression, argument_expression_list, 
                               ndi2 st (postfix_expressionleft, RPARENright)))
|       postfix_expression DOT IDENTIFIER    
                      (CMember (postfix_expression,
                                 Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
                                 false,
                                 ndi2 st (postfix_expressionleft,
                                          IDENTIFIERright)))
|       postfix_expression PTR_OP IDENTIFIER    
                      (CMember (postfix_expression, 
                                 Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
                                   true, 
                                 ndi2 st (postfix_expressionleft,
                                          IDENTIFIERright)))
|       postfix_expression INC_OP    
                      (CUnary (CPostIncOp, postfix_expression, 
                                ndi2 st (postfix_expressionleft, INC_OPright)))
|       postfix_expression DEC_OP    
                      (CUnary (CPostDecOp, postfix_expression, 
                                ndi2 st (postfix_expressionleft, DEC_OPright)))
|       LPAREN type_name RPAREN LBRACE initializer_list RBRACE    
                      (CCompoundLit (type_name, initializer_list, 
                                      ndi2 st (LPARENleft, RBRACEright)))
|       LPAREN type_name RPAREN LBRACE initializer_list COMMA RBRACE    
                      (CCompoundLit (type_name, initializer_list, 
                                      ndi2 st (LPARENleft, RBRACEright)))

argument_expression_list: 
        assignment_expression    ([assignment_expression])
|       argument_expression_list COMMA assignment_expression    
                      (argument_expression_list @ [assignment_expression])

unary_expression: 
        postfix_expression         (postfix_expression)
|       INC_OP unary_expression    (CUnary (CPreIncOp, unary_expression, 
                                     ndi2 st (INC_OPleft,
                                              unary_expressionright)))
|       DEC_OP unary_expression    (CUnary (CPreDecOp, unary_expression, 
                                     ndi2 st (DEC_OPleft,
                                              unary_expressionright)))
|       unary_operator cast_expression    
                           (CUnary (unary_operator, cast_expression, 
                                     ndi2 st (unary_operatorleft,
                                              cast_expressionright)))
|       SIZEOF unary_expression    (CSizeofExpr (unary_expression, 
                                          ndi2 st (SIZEOFleft,
                                              unary_expressionright)))
|       SIZEOF LPAREN type_name RPAREN    
                           (CSizeofType (type_name, 
                                          ndi2 st (SIZEOFleft, RPARENright)))
|       ALIGNOF LPAREN type_name RPAREN    
                           (CAlignofType
                            (type_name, ndi2 st (ALIGNOFleft, RPARENright)))

unary_operator: 
        AMP     (CAdrOp)
|       STAR    (CIndOp)
|       PLUS    (CPlusOp)
|       MINUS   (CMinOp)
|       TILDE   (CCompOp)
|       BANG    (CNegOp)

cast_expression: 
        unary_expression    (unary_expression)
|       LPAREN type_name RPAREN cast_expression    
                    (CCast (type_name, cast_expression, 
                             ndi2 st (LPARENleft, cast_expressionright)))

multiplicative_expression: 
        cast_expression    (cast_expression)
|       multiplicative_expression STAR cast_expression    
                   (CBinary (CMulOp, multiplicative_expression,
                             cast_expression, 
                              ndi2 st (multiplicative_expressionleft,
                                       cast_expressionright)))
|       multiplicative_expression SLASH cast_expression    
                   (CBinary (CDivOp, multiplicative_expression,
                             cast_expression, 
                              ndi2 st (multiplicative_expressionleft,
                                       cast_expressionright)))
|       multiplicative_expression PERCENT cast_expression    
                   (CBinary (CRmdOp, multiplicative_expression,
                             cast_expression, 
                              ndi2 st (multiplicative_expressionleft,
                                       cast_expressionright)))

additive_expression: 
        multiplicative_expression    
                   (multiplicative_expression)
|       additive_expression PLUS multiplicative_expression    
                   (CBinary (CAddOp, additive_expression,
                             multiplicative_expression, 
                              ndi2 st (additive_expressionleft,
                                       multiplicative_expressionright)))
|       additive_expression MINUS multiplicative_expression    
                   (CBinary (CSubOp, additive_expression,
                             multiplicative_expression, 
                              ndi2 st (additive_expressionleft, 
                                    multiplicative_expressionright)))

shift_expression: 
        additive_expression(additive_expression)
|       shift_expression LEFT_OP additive_expression    
                   (CBinary (CShlOp, shift_expression, additive_expression, 
                              ndi2 st (shift_expressionleft,
                                       additive_expressionright)))
|       shift_expression RIGHT_OP additive_expression    
                   (CBinary (CShrOp, shift_expression, additive_expression, 
                              ndi2 st (shift_expressionleft,
                                       additive_expressionright)))

relational_expression: 
        shift_expression(shift_expression)
|       relational_expression LT shift_expression    
                (CBinary (CLeOp, relational_expression, shift_expression, 
                           ndi2 st (relational_expressionleft,
                                    shift_expressionright)))
|       relational_expression GT shift_expression    
                (CBinary (CGrOp, relational_expression, shift_expression, 
                           ndi2 st (relational_expressionleft,
                                    shift_expressionright)))
|       relational_expression LE_OP shift_expression    
                (CBinary (CLeqOp, relational_expression, shift_expression, 
                           ndi2 st (relational_expressionleft,
                                    shift_expressionright)))
|       relational_expression GE_OP shift_expression    
                (CBinary (CGeqOp, relational_expression, shift_expression, 
                           ndi2 st (relational_expressionleft,
                                    shift_expressionright)))

equality_expression: 
        relational_expression    
                (relational_expression)
|       equality_expression EQ_OP relational_expression    
                (CBinary (CEqOp, equality_expression, relational_expression, 
                           ndi2 st (equality_expressionleft,
                                    relational_expressionright)))
|       equality_expression NE_OP relational_expression    
                (CBinary (CNeqOp, equality_expression, relational_expression, 
                           ndi2 st (equality_expressionleft,
                                    relational_expressionright)))

and_expression: 
        equality_expression    
                (equality_expression)
|       and_expression AMP equality_expression    
                (CBinary (CAndOp, and_expression, equality_expression, 
                           ndi2 st (and_expressionleft,
                                    equality_expressionright)))

exclusive_or_expression: 
        and_expression  (and_expression)
|       exclusive_or_expression CARET and_expression    
                (CBinary (CXorOp, exclusive_or_expression, and_expression, 
                           ndi2 st (exclusive_or_expressionleft,
                                    and_expressionright)))

inclusive_or_expression: 
        exclusive_or_expression    
                (exclusive_or_expression)
|       inclusive_or_expression PIPE exclusive_or_expression    
                (CBinary (COrOp, inclusive_or_expression,
                          exclusive_or_expression, 
                           ndi2 st (inclusive_or_expressionleft,
                                    exclusive_or_expressionright)))

logical_and_expression: 
        inclusive_or_expression    
                (inclusive_or_expression)
|       logical_and_expression AND_OP inclusive_or_expression    
                (CBinary (CLndOp, logical_and_expression,
                          inclusive_or_expression, 
                           ndi2 st (logical_and_expressionleft,
                                    inclusive_or_expressionright)))

logical_or_expression: 
        logical_and_expression    
                (logical_and_expression)
|       logical_or_expression OR_OP logical_and_expression    
                (CBinary (CLorOp, logical_or_expression,
                          logical_and_expression, 
                           ndi2 st (logical_or_expressionleft,
                                    logical_and_expressionright)))

conditional_expression: 
        logical_or_expression    
                (logical_or_expression)
|       logical_or_expression QUESTION expression COLON
    conditional_expression    
                (CCond (logical_or_expression, SOME expression,
                        conditional_expression, 
                         ndi2 st (logical_or_expressionleft,
                                  conditional_expressionright)))

assignment_expression: 
        conditional_expression    
                (conditional_expression)
|       unary_expression assignment_operator assignment_expression    
                (CAssign (assignment_operator, unary_expression,
                          assignment_expression, 
                           ndi2 st (unary_expressionleft,
                                    assignment_expressionright)))

assignment_operator: 
        ASSIGN        (CAssignOp)
|       MUL_ASSIGN    (CMulAssOp)
|       DIV_ASSIGN    (CDivAssOp)
|       MOD_ASSIGN    (CRmdAssOp)
|       ADD_ASSIGN    (CAddAssOp)
|       SUB_ASSIGN    (CSubAssOp)
|       LEFT_ASSIGN   (CShlAssOp)
|       RIGHT_ASSIGN  (CShrAssOp)
|       AND_ASSIGN    (CAndAssOp)
|       XOR_ASSIGN    (CXorAssOp)
|       OR_ASSIGN     (COrAssOp)

expression: 
        assignment_expression    
              (assignment_expression)
|       expression COMMA assignment_expression    
              (CComma ((case expression of CComma (l,_) => l | e => [e]) 
                        @ [assignment_expression], 
                        ndi2 st (expressionleft, assignment_expressionright)))

constant_expression: 
        conditional_expression    (conditional_expression)

declaration:
        declaration_specifiers SEMI
              (CDecl (declaration_specifiers, [],
                      ndi2 st (declaration_specifiersleft, SEMIright)))
|       declaration_specifiers init_declarator_list SEMI
              (C11_State.register_if_typedef st declaration_specifiers
               init_declarator_list;
               CDecl (declaration_specifiers, init_declarator_list,
                       ndi2 st (declaration_specifiersleft, SEMIright)))
|       static_assert_declaration
              (static_assert_declaration)

declaration_specifiers:
        storage_class_specifier declaration_specifiers
              (CStorageSpec storage_class_specifier :: declaration_specifiers)
|       storage_class_specifier
              ([CStorageSpec storage_class_specifier])
|       type_specifier declaration_specifiers
              (CTypeSpec type_specifier :: declaration_specifiers)
|       type_specifier([CTypeSpec type_specifier])
|       type_qualifier declaration_specifiers
              (CTypeQual type_qualifier :: declaration_specifiers)
|       type_qualifier([CTypeQual type_qualifier])
|       function_specifier declaration_specifiers
              (CFunSpec function_specifier :: declaration_specifiers)
|       function_specifier
              ([CFunSpec function_specifier])
|       alignment_specifier declaration_specifiers
              (CAlignSpec alignment_specifier :: declaration_specifiers)
|       alignment_specifier
              ([CAlignSpec alignment_specifier])

init_declarator_list:
        init_declarator
              ([init_declarator])
|       init_declarator_list COMMA init_declarator
              (init_declarator_list @ [init_declarator])

init_declarator:
        declarator ASSIGN initializer
              ((SOME declarator, SOME initializer), NONE)
|       declarator    ((SOME declarator, NONE), NONE)

storage_class_specifier: 
        TYPEDEF       (CTypedef (ndi st TYPEDEFleft))
|       EXTERN        (CExtern (ndi st EXTERNleft))
|       STATIC        (CStatic (ndi st STATICleft))
|       THREAD_LOCAL  (CThread (ndi st THREAD_LOCALleft))
|       AUTO          (CAuto (ndi st AUTOleft))
|       REGISTER      (CRegister (ndi st REGISTERleft))

type_specifier: 
        VOID          (CVoidType (ndi st VOIDleft))
|       CHAR          (CCharType (ndi st CHARleft))
|       SHORT         (CShortType (ndi st SHORTleft))
|       INT           (CIntType (ndi st INTleft))
|       LONG          (CLongType (ndi st LONGleft))
|       FLOAT         (CFloatType (ndi st FLOATleft))
|       DOUBLE        (CDoubleType (ndi st DOUBLEleft))
|       SIGNED        (CSignedType (ndi st SIGNEDleft))
|       UNSIGNED      (CUnsigType (ndi st UNSIGNEDleft))
|       BOOL          (CBoolType (ndi st BOOLleft))
|       COMPLEX       (CComplexType (ndi st COMPLEXleft))
|       IMAGINARY     (CComplexType (ndi st IMAGINARYleft))
|       atomic_type_specifier    
              (atomic_type_specifier)
|       struct_or_union_specifier    
              (struct_or_union_specifier)
|       enum_specifier(enum_specifier)
|       TYPEDEF_NAME  (CTypeDef
                       (Ident (TYPEDEF_NAME, 0, ndi st TYPEDEF_NAMEleft),
                        ndi st TYPEDEF_NAMEleft))

struct_or_union_specifier: 
        struct_or_union LBRACE struct_declaration_list RBRACE    
              (CSUType (CStruct
                        (struct_or_union, NONE, SOME struct_declaration_list,
                         [], 
                                   ndi2 st (struct_or_unionleft, RBRACEright)), 
                         ndi2 st (struct_or_unionleft, RBRACEright)))
|       struct_or_union IDENTIFIER LBRACE struct_declaration_list RBRACE    
              (CSUType (CStruct
                        (struct_or_union,
                         SOME (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)), 
                         SOME struct_declaration_list, [],
                           ndi2 st (struct_or_unionleft, RBRACEright)), 
                         ndi2 st (struct_or_unionleft, RBRACEright)))
|       struct_or_union IDENTIFIER    
              (CSUType (CStruct (struct_or_union, 
                                   SOME (Ident
                                         (IDENTIFIER, 0,
                                          ndi st IDENTIFIERleft)),NONE,[], 
                                         ndi2 st (struct_or_unionleft,
                                             IDENTIFIERright)), 
                         ndi2 st (struct_or_unionleft, IDENTIFIERright)))

struct_or_union: 
        STRUCT        (CStructTag)
|       UNION         (CUnionTag)

struct_declaration_list: 
        struct_declaration    
              ([struct_declaration])
|       struct_declaration_list struct_declaration    
              (struct_declaration_list @ [struct_declaration])

struct_declaration: 
        specifier_qualifier_list SEMI    
              (CDecl (specifier_qualifier_list, [], 
                       ndi2 st (specifier_qualifier_listleft, SEMIright)))
|       specifier_qualifier_list struct_declarator_list SEMI    
              (CDecl (specifier_qualifier_list, struct_declarator_list, 
                       ndi2 st (specifier_qualifier_listleft, SEMIright)))
|       static_assert_declaration    
              (static_assert_declaration)

specifier_qualifier_list: 
        type_specifier specifier_qualifier_list    
              (CTypeSpec type_specifier :: specifier_qualifier_list)
|       type_specifier([CTypeSpec type_specifier])
|       type_qualifier specifier_qualifier_list    
              (CTypeQual type_qualifier :: specifier_qualifier_list)
|       type_qualifier([CTypeQual type_qualifier])

struct_declarator_list: 
        struct_declarator    
              ([struct_declarator])
|       struct_declarator_list COMMA struct_declarator    
              (struct_declarator_list @ [struct_declarator])

struct_declarator: 
        COLON constant_expression    
              ((NONE, NONE), SOME constant_expression)
|       declarator COLON constant_expression    
              ((SOME declarator, NONE), SOME constant_expression)
|       declarator    ((SOME declarator, NONE), NONE)

enum_specifier: 
        ENUM LBRACE enumerator_list RBRACE    
              (CEnumType (CEnum (NONE, SOME enumerator_list, [], 
                              ndi2 st (ENUMleft, RBRACEright)),
                                ndi2 st (ENUMleft, RBRACEright)))
|       ENUM LBRACE enumerator_list COMMA RBRACE    
              (CEnumType (CEnum (NONE, SOME enumerator_list, [], 
                                   ndi2 st (ENUMleft, RBRACEright)), 
                           ndi2 st (ENUMleft, RBRACEright)))
|       ENUM IDENTIFIER LBRACE enumerator_list RBRACE    
              (CEnumType
               (CEnum (SOME (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)), 
                                   SOME enumerator_list, [],
                                     ndi2 st (ENUMleft, RBRACEright)), 
                           ndi2 st (ENUMleft, RBRACEright)))
|       ENUM IDENTIFIER LBRACE enumerator_list COMMA RBRACE    
              (CEnumType
               (CEnum (SOME (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)), 
                                         SOME enumerator_list, [], 
                                   ndi2 st (ENUMleft, RBRACEright)), 
                           ndi2 st (ENUMleft, RBRACEright)))
|       ENUM IDENTIFIER
              (CEnumType
               (CEnum (SOME (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)), 
                                   NONE, [],
                                     ndi2 st (ENUMleft, IDENTIFIERright)), 
                           ndi2 st (ENUMleft, IDENTIFIERright)))

enumerator_list: 
        enumerator    ([enumerator])
|       enumerator_list COMMA enumerator    
              (enumerator_list @ [enumerator])

enumerator: 
        enumeration_constant ASSIGN constant_expression    
              (enumeration_constant, SOME constant_expression)
|       enumeration_constant    
              (enumeration_constant, NONE)

atomic_type_specifier: 
        ATOMIC LPAREN type_name RPAREN    
              (CAtomicType (type_name, ndi2 st (ATOMICleft, RPARENright)))

type_qualifier: 
        CONST         (CConstQual (ndi st CONSTleft))
|       RESTRICT      (CRestrQual (ndi st RESTRICTleft))
|       VOLATILE      (CVolatQual (ndi st VOLATILEleft))
|       ATOMIC        (CAtomicQual (ndi st ATOMICleft))

function_specifier: 
        INLINE        (CInlineQual (ndi st INLINEleft))
|       NORETURN      (CNoreturnQual (ndi st NORETURNleft))

alignment_specifier: 
        ALIGNAS LPAREN type_name RPAREN    
              (CAlignAsType (type_name, ndi2 st (ALIGNASleft, RPARENright)))
|       ALIGNAS LPAREN constant_expression RPAREN    
              (CAlignAsExpr
               (constant_expression, ndi2 st (ALIGNASleft, RPARENright)))

declarator: 
        pointer direct_declarator    
              (let val (io, derived) = direct_declarator 
               in mk_declarator (io, pointer @ derived, NONE, [], 
                                 ndi2 st (pointerleft, direct_declaratorright)) 
               end)
|       direct_declarator    
              (let val (io, derived) = direct_declarator 
               in mk_declarator (io, derived, NONE, [], 
                                 ndi2 st (direct_declaratorleft,
                                          direct_declaratorright)) 
               end)

direct_declarator: 
        IDENTIFIER    (SOME (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)), [])
|       LPAREN declarator RPAREN    
              (let val CDeclr (io, derived, _, _, _) = declarator
               in (io, derived) end)
|       direct_declarator LBRACKET RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CArrDeclr ([], CNoArrSize false, 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET STAR RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CArrDeclr ([], CNoArrSize false, 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET STATIC type_qualifier_list
    assignment_expression RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CArrDeclr (type_qualifier_list, 
                                        CArrSize (true, assignment_expression), 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET STATIC assignment_expression RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d
                   @ [CArrDeclr ([], CArrSize (true, assignment_expression), 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET type_qualifier_list STAR RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CArrDeclr (type_qualifier_list, CNoArrSize false, 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET type_qualifier_list STATIC
    assignment_expression RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d
                   @ [CArrDeclr
                      (type_qualifier_list,
                       CArrSize (true, assignment_expression), 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET type_qualifier_list assignment_expression
    RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d
                   @ [CArrDeclr
                      (type_qualifier_list,
                       CArrSize (false, assignment_expression), 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET type_qualifier_list RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CArrDeclr (type_qualifier_list, CNoArrSize false, 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LBRACKET assignment_expression RBRACKET    
              (let val (io, d) = direct_declarator 
               in (io, d
                   @ [CArrDeclr ([], CArrSize (false, assignment_expression), 
                                        ndi2 st (direct_declaratorleft,
                                            RBRACKETright))]) 
               end)
|       direct_declarator LPAREN parameter_type_list RPAREN    
              (let val (io, d) = direct_declarator 
                   val (params, ellipsis) = parameter_type_list 
               in (io, d @ [CFunDeclr (Right (params, ellipsis), [], 
                                        ndi2 st (direct_declaratorleft,
                                            RPARENright))]) 
               end)
|       direct_declarator LPAREN RPAREN    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CFunDeclr (Right ([], false), [], 
                                               ndi2 st (direct_declaratorleft,
                                                   RPARENright))]) 
               end)
|       direct_declarator LPAREN identifier_list RPAREN    
              (let val (io, d) = direct_declarator 
               in (io, d @ [CFunDeclr (Left identifier_list, [], 
                                        ndi2 st (direct_declaratorleft,
                                            RPARENright))]) 
               end)

pointer:STAR type_qualifier_list pointer    
             (CPtrDeclr (type_qualifier_list, 
                          ndi2 st (STARleft, type_qualifier_listright))
                            :: pointer)
|       STAR type_qualifier_list    
             ([CPtrDeclr
               (type_qualifier_list,
                ndi2 st (STARleft, type_qualifier_listright))])
|       STAR pointer (CPtrDeclr ([], ndi st STARleft) :: pointer)
|       STAR         ([CPtrDeclr ([], ndi st STARleft)])

type_qualifier_list: 
        type_qualifier
             ([type_qualifier])
|       type_qualifier_list type_qualifier    
             (type_qualifier_list @ [type_qualifier])

parameter_type_list: 
        parameter_list COMMA ELLIPSIS    
             (parameter_list, true)
|       parameter_list(parameter_list, false)

parameter_list: 
        parameter_declaration    
             ([parameter_declaration])
|       parameter_list COMMA parameter_declaration    
             (parameter_list @ [parameter_declaration])

parameter_declaration: 
        declaration_specifiers declarator    
             (mk_type_decl (declaration_specifiers, SOME declarator, 
                            ndi2 st (declaration_specifiersleft,
                                     declaratorright)))
|       declaration_specifiers abstract_declarator    
             (mk_type_decl (declaration_specifiers, SOME abstract_declarator, 
                            ndi2 st (declaration_specifiersleft,
                                     abstract_declaratorright)))
|       declaration_specifiers    
             (mk_type_decl
              (declaration_specifiers, NONE, ndi st declaration_specifiersleft))

identifier_list: 
        IDENTIFIER    ([Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)])
|       identifier_list COMMA IDENTIFIER    
              (identifier_list @ [Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft)])

type_name: specifier_qualifier_list abstract_declarator    
              (mk_type_decl
               (specifier_qualifier_list, SOME abstract_declarator, 
                             ndi2 st (specifier_qualifier_listleft,
                                      abstract_declaratorright)))
|       specifier_qualifier_list    
              (mk_type_decl
               (specifier_qualifier_list, NONE,
                ndi st specifier_qualifier_listleft))

abstract_declarator: 
        pointer direct_abstract_declarator    
              (mk_declarator
               (NONE, pointer @ direct_abstract_declarator, NONE, [], 
                              ndi2 st (pointerleft,
                                       direct_abstract_declaratorright)))
|       pointer       (mk_declarator
                       (NONE, pointer, NONE, [], ndi st pointerleft))
|       direct_abstract_declarator    
              (mk_declarator (NONE, direct_abstract_declarator, NONE, [], 
                              ndi2 st (direct_abstract_declaratorleft, 
                                    direct_abstract_declaratorright)))

direct_abstract_declarator: 
        LPAREN abstract_declarator RPAREN    
              (let val CDeclr (_, d, _, _, _) = abstract_declarator in d end)
|       LBRACKET RBRACKET    
              ([CArrDeclr
                ([], CNoArrSize false, ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET STAR RBRACKET    
              ([CArrDeclr
                ([], CNoArrSize false, ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET STATIC type_qualifier_list assignment_expression RBRACKET    
              ([CArrDeclr
                (type_qualifier_list, CArrSize (true, assignment_expression), 
                            ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET STATIC assignment_expression RBRACKET    
              ([CArrDeclr ([], CArrSize (true, assignment_expression), 
                            ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET type_qualifier_list STATIC assignment_expression RBRACKET    
              ([CArrDeclr
                (type_qualifier_list, CArrSize (true, assignment_expression), 
                            ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET type_qualifier_list assignment_expression RBRACKET    
              ([CArrDeclr
                (type_qualifier_list, CArrSize (false, assignment_expression), 
                            ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET type_qualifier_list RBRACKET    
              ([CArrDeclr (type_qualifier_list, CNoArrSize false, 
                            ndi2 st (LBRACKETleft, RBRACKETright))])
|       LBRACKET assignment_expression RBRACKET    
              ([CArrDeclr ([], CArrSize (false, assignment_expression), 
                            ndi2 st (LBRACKETleft, RBRACKETright))])
|       direct_abstract_declarator LBRACKET RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr ([], CNoArrSize false, 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET STAR RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr ([], CNoArrSize false, 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET STATIC type_qualifier_list
    assignment_expression RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr
                  (type_qualifier_list, CArrSize (true, assignment_expression), 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET STATIC assignment_expression
    RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr ([], CArrSize (true, assignment_expression), 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET type_qualifier_list
    assignment_expression RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr
                  (type_qualifier_list,
                   CArrSize (false, assignment_expression), 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET type_qualifier_list STATIC
    assignment_expression RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr
                  (type_qualifier_list, CArrSize (true, assignment_expression), 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET type_qualifier_list RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr (type_qualifier_list, CNoArrSize false, 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       direct_abstract_declarator LBRACKET assignment_expression RBRACKET    
              (direct_abstract_declarator 
               @ [CArrDeclr ([], CArrSize (false, assignment_expression), 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RBRACKETright))])
|       LPAREN RPAREN
    ([CFunDeclr (Right ([], false), [], ndi2 st (LPARENleft, RPARENright))])
|       LPAREN parameter_type_list RPAREN    
              (let val (params, ell) = parameter_type_list 
               in [CFunDeclr
                   (Right (params, ell),[], ndi2 st (LPARENleft, RPARENright))]
                     end)
|       direct_abstract_declarator LPAREN RPAREN    
              (direct_abstract_declarator 
               @ [CFunDeclr (Right ([], false), [], 
                              ndi2 st (direct_abstract_declaratorleft,
                                       RPARENright))])
|       direct_abstract_declarator LPAREN parameter_type_list RPAREN    
              (let val (params, ell) = parameter_type_list 
               in direct_abstract_declarator 
                  @ [CFunDeclr (Right (params, ell), [], 
                                 ndi2 st (direct_abstract_declaratorleft,
                                          RPARENright))] 
               end)

initializer: 
        LBRACE initializer_list RBRACE    
              (CInitList (initializer_list, ndi2 st (LBRACEleft, RBRACEright)))
|       LBRACE initializer_list COMMA RBRACE    
              (CInitList (initializer_list, ndi2 st (LBRACEleft, RBRACEright)))
|       assignment_expression    
              (CInitExpr
               (assignment_expression, ndi st assignment_expressionleft))

initializer_list: 
        designation initializer    
              ([(designation, initializer)])
|       initializer   ([([], initializer)])
|       initializer_list COMMA designation initializer    
              (initializer_list @ [(designation, initializer)])
|       initializer_list COMMA initializer    
              (initializer_list @ [([], initializer)])

designation: designator_list ASSIGN    (designator_list)

designator_list: 
        designator    ([designator])
|       designator_list designator    
              (designator_list @ [designator])

designator: 
        LBRACKET constant_expression RBRACKET    
              (CArrDesig
               (constant_expression, ndi2 st (LBRACKETleft, RBRACKETright)))
|       DOT
    IDENTIFIER(CMemberDesig (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft), 
                              ndi2 st (DOTleft, IDENTIFIERright)))

static_assert_declaration: 
        STATIC_ASSERT LPAREN constant_expression COMMA STRING_LITERAL RPAREN
          SEMI    
              (CStaticAssert (constant_expression, 
                               CStrLit (parse_c_string STRING_LITERAL,
                                        ndi st STRING_LITERALleft), 
                               ndi2 st (STATIC_ASSERTleft, SEMIright)))

statement: 
        labeled_statement    
              (labeled_statement)
|       compound_statement    
              (compound_statement)
|       expression_statement    
              (expression_statement)
|       selection_statement    
              (selection_statement)
|       iteration_statement    
              (iteration_statement)
|       jump_statement(jump_statement)

labeled_statement: 
        IDENTIFIER COLON statement    
              (CLabel (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft), statement,
                       [], 
                        ndi2 st (IDENTIFIERleft, statementright)))
|       CASE constant_expression COLON statement    
              (CCase (constant_expression, statement,
                      ndi2 st (CASEleft, statementright)))
|       DEFAULT COLON statement    
              (CDefault (statement, ndi2 st (DEFAULTleft, statementright)))

compound_statement: LBRACE RBRACE    
              (CCompound ([], [], ndi2 st (LBRACEleft, RBRACEright)))
|       LBRACE block_item_list RBRACE    
              (CCompound
               ([], block_item_list, ndi2 st (LBRACEleft, RBRACEright)))

block_item_list: 
        block_item    ([block_item])
|       block_item_list block_item    
              (block_item_list @ [block_item])

block_item: declaration    
              (CBlockDecl declaration)
|       statement     (CBlockStmt statement)

expression_statement: 
        SEMI          (CExpr (NONE, ndi st SEMIleft))
|       expression
    SEMI(CExpr (SOME expression, ndi2 st (expressionleft, SEMIright)))

selection_statement: 
        IF LPAREN expression RPAREN statement ELSE statement    
           (CIf (expression, statement1, SOME statement2,
                 ndi2 st (IFleft, statement2right)))
|       IF LPAREN expression RPAREN statement    
           (CIf (expression, statement, NONE, ndi2 st (IFleft, statementright)))
|       SWITCH LPAREN expression RPAREN statement    
           (CSwitch (expression, statement,
                     ndi2 st (SWITCHleft, statementright)))

iteration_statement: 
        WHILE LPAREN expression RPAREN statement    
           (CWhile (expression, statement, false,
                    ndi2 st (WHILEleft, statementright)))
|       DO statement WHILE LPAREN expression RPAREN SEMI    
           (CWhile (expression, statement, true, ndi2 st (DOleft, SEMIright)))
|       FOR LPAREN expression_statement expression_statement RPAREN
    statement    
           (CFor (Left (case expression_statement1 of CExpr (eo,_) => eo), 
                (case expression_statement2 of CExpr (eo,_) => eo), NONE,
                  statement, 
           ndi2 st (FORleft, statementright)))
|       FOR LPAREN expression_statement expression_statement expression RPAREN
    statement    
           (CFor (Left (case expression_statement1 of CExpr (eo,_) => eo), 
           (case expression_statement2 of CExpr (eo,_) => eo), SOME expression,
             statement, 
           ndi2 st (FORleft, statementright)))
|       FOR LPAREN declaration expression_statement RPAREN statement    
           (CFor (Right declaration,
                  (case expression_statement of CExpr (eo,_) => eo), 
           NONE, statement, ndi2 st (FORleft, statementright)))
|       FOR LPAREN declaration expression_statement expression RPAREN
    statement    
           (CFor (Right declaration,
                  (case expression_statement of CExpr (eo,_) => eo), 
           SOME expression, statement, ndi2 st (FORleft, statementright)))

jump_statement: 
        GOTO IDENTIFIER SEMI    
           (CGoto (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
                   ndi2 st (GOTOleft, SEMIright)))
|       CONTINUE SEMI    
           (CCont (ndi2 st (CONTINUEleft, SEMIright)))
|       BREAK SEMI    
           (CBreak (ndi2 st (BREAKleft, SEMIright)))
|       RETURN SEMI    
           (CReturn (NONE, ndi2 st (RETURNleft, SEMIright)))
|       RETURN expression SEMI    
           (CReturn (SOME expression, ndi2 st (RETURNleft, SEMIright)))

translation_unit: 
        external_declaration    
           (case external_declaration of SOME e => [e] | NONE => [])
|       translation_unit external_declaration    
           (translation_unit
            @ (case external_declaration of SOME e => [e] | NONE => []))

external_declaration: 
        function_definition    
           (SOME (CFDefExt function_definition))
|       declaration    
           (SOME (CDeclExt declaration))
|       preproc_directive
           (SOME (CPPExt preproc_directive))

preproc_directive:
        INCLUDE HEADER_NAME
           (let val system = String.isPrefix "<" HEADER_NAME
        val name =
          String.substring (HEADER_NAME, 1, String.size HEADER_NAME - 2)
            in CPPInclude
              (system, name, ndi2 st (INCLUDEleft, HEADER_NAMEright),
               ndi st HEADER_NAMEleft) end)
|       DEFINE IDENTIFIER constant_expression
           (CPPDefine
            (Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft), constant_expression,
                ndi2 st (DEFINEleft, constant_expressionright)))
|       DEFINE DEFINE_LPAREN RPAREN constant_expression
           (CPPDefineFun
            (Ident (DEFINE_LPAREN, 0, ndi st DEFINE_LPARENleft), [],
             constant_expression,
                   ndi2 st (DEFINEleft, constant_expressionright)))
|       DEFINE DEFINE_LPAREN identifier_list RPAREN constant_expression
           (CPPDefineFun
            (Ident (DEFINE_LPAREN, 0, ndi st DEFINE_LPARENleft),
             identifier_list, constant_expression,
                   ndi2 st (DEFINEleft, constant_expressionright)))
|       IFDEF IDENTIFIER external_declaration_list ENDIF
           (CPPIfdef
            (false, Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
             external_declaration_list, [],
               ndi2 st (IFDEFleft, ENDIFright)))
|       IFDEF IDENTIFIER external_declaration_list PP_ELSE
    external_declaration_list ENDIF
           (CPPIfdef (false, Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
               external_declaration_list1, external_declaration_list2,
               ndi2 st (IFDEFleft, ENDIFright)))
|       IFNDEF IDENTIFIER external_declaration_list ENDIF
           (CPPIfdef
            (true, Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
             external_declaration_list, [],
               ndi2 st (IFNDEFleft, ENDIFright)))
|       IFNDEF IDENTIFIER external_declaration_list PP_ELSE
    external_declaration_list ENDIF
           (CPPIfdef (true, Ident (IDENTIFIER, 0, ndi st IDENTIFIERleft),
               external_declaration_list1, external_declaration_list2,
               ndi2 st (IFNDEFleft, ENDIFright)))

external_declaration_list:    ([])
|       external_declaration_list external_declaration    
            (external_declaration_list
             @ (case external_declaration of SOME e => [e] | NONE => []))

function_definition: 
        declaration_specifiers declarator declaration_list
          compound_statement    
           (CFunDef (declaration_specifiers, declarator, declaration_list,
                     compound_statement, 
              ndi2 st (declaration_specifiersleft, compound_statementright)))
|       declaration_specifiers declarator compound_statement    
           (CFunDef (declaration_specifiers, declarator, [],
                     compound_statement, 
              ndi2 st (declaration_specifiersleft, compound_statementright)))

declaration_list: 
        declaration    
           ([declaration])
|       declaration_list declaration    
           (declaration_list @ [declaration])
\<close>

section\<open>Running the Parser\<close>

text\<open>
  \<^verbatim>\<open>C11_Parse\<close> runs the generated lexer/parser pair on a source. Every call
  creates its own \<^verbatim>\<open>C11_State\<close> and gives it to the lexer and to the parser, so
  calls are independent and may run concurrently. The typedef names of an
  \<^emph>\<open>accepted\<close> parse are merged into the session's set (\<^verbatim>\<open>C11_Typedefs\<close>); a parse
  that fails, or a \<open>_reject\<close> parse (which must leave no trace), merges nothing.

  \<open>parse_loud\<close> uses the library's error reporting (\<^ML>\<open>Lex_yacc_state.print_error\<close>,
  which also leaves error markup in the editor). \<open>parse_quiet\<close> is for the
  \<open>_reject\<close> commands: a locally declared exception, not \<open>print_error\<close> (which
  reports PIDE error markup before raising, and raises an exception Isabelle/ML
  cannot reliably catch by identity across the SML sandbox boundary), so that no
  spurious error markup is left on expected-to-fail input.
\<close>

ML\<open>
structure C11_Parse = struct

structure P = C11.C11Parser
structure T = C11.C11LrVals.Tokens

fun parse_with commit mk_err ctxt source =
  let
    val st = C11_State.init ctxt source
    val base = #base st
    val input_text = Lex_yacc_state.text_of base
    val consumed = Unsynchronized.ref false
    fun input_string _ = if !consumed then ""
      else (consumed := true; input_text)
    val lexer = P.makeLexer input_string st
    val eof_pos = Lex_yacc_state.get_pos base (String.size input_text)
    val dummyEOF = T.EOF (eof_pos, eof_pos)
    val err = mk_err st
    fun loop lexer =
      let
        val (res, lexer) = P.parse (0, lexer, err, st)
        val (next, lexer) = P.Stream.get lexer
      in if P.sameToken (next, dummyEOF) then res else loop lexer end
    val res = loop lexer
    val _ = (case res of SOME _ =>
             if commit then C11_State.commit st else () | NONE => ())
  in res end

fun parse_loud ctxt source =
  parse_with true (fn st => Lex_yacc_state.print_error (#base st)) ctxt source

exception Rejected of string
fun quiet_error (s : string, _ : Position.T, _ : Position.T) = raise Rejected s

fun parse_quiet ctxt source = parse_with false (K quiet_error) ctxt source

end
\<close>

end
