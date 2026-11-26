(******************************************************************************
 * Copyright (c) University of Paris-Saclay 2026
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * This is an LLM-generated replication of the Isabelle/C version 2 design to
 * the programming language C11. It provides an efficient parser for C11, deeply
 * integrated into the Isabelle/PIDE document model, allowing external files as
 * well as in-theory code-snippets which are transparent to the underlying
 * theory. It provides an API for the generated AST’s, and an API to hook up
 * semantic backends that compile these AST’s to theory extensions in
 * Isabelle/HOL. Members of the family come with a C11-specific antiquotation
 * mechanism allowing programmable links to the semantic backends as necessary
 * for support of program-annotations with HOL formulas.
 *
 * This session is part of the Isabelle Programming Language Toolkit
 * (Isabelle/PLTk). The generation has been done with Claude Sonnet 5.5; while
 * the replicants come with a detailed (generated) test-suite for C11, I expect
 * that human users might find errors or inconsistencies; experience reports and
 * comments are therefore welcomed. The concrete and abstract syntax, being
 * generated from Isabelle/LexYacc specifications, should be easy to modify and
 * adapt.
 *
 * All rights reserved.
 *
 * Redistribution and use in source and binary forms, with or without
 * modification, are permitted provided that the following conditions are met:
 *
 * * Redistributions of source code must retain the above copyright notice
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

theory C11
  imports  "C11_Parser" "C11_AnaEval" "../../Isabelle_Lex-Yacc/Doc_Listing"
  keywords "c11" "c11_ident" "c11_expr" "c11_statement" "c11_predef" :: thy_decl
  and      "c11_file" :: thy_load
  and      "c11_reject" "c11_ident_reject" "c11_expr_reject"
    "c11_statement_reject" :: diag
  and      "set_cenv_default" "reset_cenv" :: thy_decl
  and      "setup_backend" :: thy_decl
  and      "c11_export_h" "c11_export_c" :: thy_decl
  and      "exports" "verbatim"
begin

text\<open>
  This theory implements the ANSI C11 grammar as a ml-lex/ml-yacc lexer/parser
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
  whichever one actually matched into \<^verbatim>\<open>c_ast_root\<close>'s \<open>Id\<close>/\<open>Expr\<close>/\<open>Stmt\<close>/\<open>Units\<close>
  case respectively - a bare identifier resolves to \<open>Id\<close>, not to the (also
  grammatically valid) one-token \<open>Expr\<close> reading, since \<open>start_rule\<close> lists the
  \<open>IDENTIFIER\<close> alternative first and ml-yacc's reduce/reduce conflict resolution
  favours the earlier-declared rule. A handful of deliberate, documented
  simplifications keep this a tractable single pass rather than a full semantic
  C front-end: array-declarator type-qualifier lists are dropped (\<^verbatim>\<open>cArraySize\<close>
  has no room for them); a parenthesized declarator that itself has a pointer
  prefix \<^emph>\<open>and\<close> further suffixes attached outside the parens does not get fully
  correct suffix-binding precedence (the classic C "declarator inversion"
  problem, needing a genuine closure-based rewrite to solve properly);
  \<open>_Imaginary\<close> maps onto the same \<open>CComplexType0\<close> as \<open>_Complex\<close>, since
  \<^verbatim>\<open>c11_ast.ML\<close>'s \<open>cTypeSpecifier\<close> - inherited from language-c - has no separate
  case for it; and a small fragment of the C preprocessor is recognized directly
  and kept as genuine AST nodes rather than being silently discarded - see the
  dedicated paragraph on \<open>preproc_directive\<close> below for exactly which forms and
  how \<^verbatim>\<open>c11_ast.ML\<close>'s \<open>cPreprocDirective\<close>/\<open>CPPExt0\<close> represent them.
  Constant-literal parsing (integer bases/suffixes, character/string escapes) is
  similarly modest rather than exhaustive; see the comments on
  \<open>parse_c_integer\<close>/\<open>parse_c_char\<close>/\<open>unescape_c\<close> below. Following the reference
  grammar's own note, identifiers are never lexed as \<open>TYPEDEF_NAME\<close> or
  \<open>ENUMERATION_CONSTANT\<close> (which would require a symbol table); these tokens
  remain part of the grammar, but are only ever produced were a symbol table to
  be added later. The grammar has two known shift/reduce conflicts (the dangling
  \<open>ELSE\<close> and the \<open>ATOMIC\<close>/\<open>type_name\<close> ambiguity), both correctly resolved by
  ml-yacc's default shift preference, exactly as documented for the reference
  grammar.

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
  simply be syntactically well-formed. \<open>#include\<close> is the one exception: since
  \<open>c11_predef\<close> (below), it has the one further semantics of applying whichever
  header effect was registered under that exact name (\<^verbatim>\<open>CEnv.predefined_envs\<close>) to
  \<open>cenv\<close> at that point - still a no-op, as before, for any header \<open>c11_predef\<close>
  never declared anywhere in scope.
\<close>

section\<open>Relation to Isabelle/C (AFP)\<close>

text\<open>
  This theory is a small-scale, from-scratch re-design to the \<^verbatim>\<open>Isabelle_C\<close> AFP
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
    examples referenced above). The test sections in \<^verbatim>\<open>C11_Tests.thy\<close> adapt what
    is in scope for a bare recognizer without a symbol table or macro expansion
    from both files - comment nesting, the \<open>@tag \<open>...\<close>\<close> examples, and (where the
    underlying \<open>.c\<close> files are locally available) \<open>c11_file\<close> on a handful of
    \<^verbatim>\<open>parser_menhir\<close> tests - while using \<open>c11_reject\<close> to document, rather than
    silently skip, the constructs that fall outside this fragment's scope (real
    \<open>#define\<close>/\<open>#if\<close>/\<open>#elif\<close>, backslash-newline splicing, \<open>_Pragma\<close>).

\<close>

subsection\<open>Defining the Isar-toplevel Commands\<close>

text\<open>
  Four accepting commands share the one grammar (\<open>C11.parse_source\<close>, whose
  \<open>start_rule\<close> can produce any of \<open>Id\<close>/\<open>Expr\<close>/\<open>Stmt\<close>/\<open>Units\<close>), each simply
  \<^emph>\<open>gating\<close> on the shape it wants rather than having its own grammar entry point:
  \<open>c11\<close>/\<open>c11_file\<close> are reserved for a whole translation unit (\<open>Units\<close>) and error
  if the input parses as anything else, while
  \<open>c11_ident\<close>/\<open>c11_expr\<close>/\<open>c11_statement\<close> each similarly require
  \<open>Id\<close>/\<open>Expr\<close>/\<open>Stmt\<close>. Every successful parse is stored into \<^verbatim>\<open>CEnv\<close>'s AST store
  (\<^verbatim>\<open>CEnv.Ast_Store\<close>, in its own \<^verbatim>\<open>C11_Env.thy\<close>, imported here transitively via
  \<^verbatim>\<open>C11_AnaEval.thy\<close>) under a fresh, per-theory \<open>store_root\<close> key - \<^verbatim>\<open>open CEnv\<close>
  below makes \<open>store_root\<close>/\<open>get_ast\<close>/\<open>\<dots>\<close> usable unqualified throughout the rest
  of this theory. \<open>AnaEval.analyse_and_eval\<close> also runs on every successful
  parse, \<open>c11\<close> included, but only \<open>c11\<close>/\<open>c11_file\<close>'s own antiquotation actions
  are actually chained onto the stored theory (\<open>full_eval_and_store\<close>, called
  directly by \<open>run_c11\<close>/\<open>run_c11_file\<close>, not by \<open>run_c11_kind\<close>):
  \<open>c11_ident\<close>/\<open>c11_expr\<close>/\<open>c11_statement\<close> (\<open>run_c11_kind\<close>'s own remaining
  callers) are syntax-checks on a single fragment, not a compilation unit, so
  \<open>analyse_and_eval\<close> is run there purely for its \<^emph>\<open>side effect\<close> - the
  declaration/use hyperlinking reported via \<^ML>\<open>Position.report\<close> during the walk -
  and its returned theory and antiquotation actions are deliberately discarded
  rather than persisted. Each accepting command has a \<open>_reject\<close> counterpart
  (\<open>c11_reject\<close> - pre-existing, kept general-purpose across all four shapes -
  and the three new \<open>c11_ident_reject\<close>/\<open>c11_expr_reject\<close>/
  \<open>c11_statement_reject\<close>) that documents a fragment as correctly \<^emph>\<open>not\<close> that
  shape: either a genuine parse failure, or a successful parse of the \<^emph>\<open>wrong\<close>
  shape - both count as "rejected" for that command's purposes, since the
  command's contract is "this fragment is a valid \<open>X\<close>", not merely "this
  fragment parses somehow". Reject variants never touch the AST store.
\<close>
ML\<open>
local open CEnv in

(* A shallow, top-level-only summary of the parsed result - not a full AST
   pretty-printer - just enough to confirm, from "c11" and friends, that a
   real AST (positions and comment counts included) came out the other end,
   not only that parsing succeeded. *)
fun string_of_root (C_Ast.Id (C_Ast.Ident (s, _, ndI))) =
      "Id " ^ s ^ " " ^ Position.here (C_Ast.pos_of_NodeInfo ndI)
  | string_of_root (C_Ast.Expr e) =
      "Expr " ^ Position.here (C_Ast.pos_of_CExpr e)
  | string_of_root (C_Ast.Stmt s) =
      "Stmt " ^ Position.here (C_Ast.pos_of_CStat s)
  | string_of_root (C_Ast.Units us) =
      "Units (" ^ Int.toString (length us) ^ " top-level declaration(s))"

fun classify (C_Ast.Id _) = "identifier"
  | classify (C_Ast.Expr _) = "expression"
  | classify (C_Ast.Stmt _) = "statement"
  | classify (C_Ast.Units _) = "translation unit"

val is_units = fn C_Ast.Units _ => true | _ => false
val is_id    = fn C_Ast.Id _ => true | _ => false
val is_expr  = fn C_Ast.Expr _ => true | _ => false
val is_stmt  = fn C_Ast.Stmt _ => true | _ => false

fun require_kind check kind_name cmd_name root =
  if check root then root
  else error (cmd_name ^ " is reserved for a " ^ kind_name ^
              "; this input parses instead as a " ^ classify root ^ ".")

(* Shared by every accepting command: parse, gate on the expected shape, store
   under a fresh CEnv.Ast_Store key, and report both. (The comments a parse
   collects live in that parse's own state object, see C11_Parser.thy, so
   nothing has to be cleared between parses.)

   "full_eval" distinguishes "c11" (a whole translation unit, i.e. genuinely a
   compilation unit) from "c11_ident"/"c11_expr"/"c11_statement" (a syntax
   check on a single fragment): "analyse_and_eval" always runs - it is what
   produces the declaration/use hyperlinking reported via "Position.report"
   during the walk, wanted for all four - but only under "full_eval" are its
   returned antiquotation actions actually sorted by "level", chained, and
   used as the theory the parsed AST is stored under; otherwise that returned
   theory (and the antiquotation actions) are simply discarded and the
   original "thy" is used for storing instead, exactly as if
   "analyse_and_eval" had not been called at all except for its side effect. *)
(* Shared by every command that treats its parsed root under "full_eval =
   true" semantics (a genuine whole translation unit, currently "c11" and
   "c11_file"): runs "analyse_and_eval", chains its collected antiquotation
   actions in ascending "level" order - each against the theory the previous
   one produced ("level" is the author's own explicit ordering knob, see
   "@tag(level) ..." in C11_Parser.thy, so equal levels keep their relative,
   i.e. textual, order, which "sort" already guarantees being stable) -
   against the theory "analyse_and_eval" itself returns, then stores the
   root and reports both. Factored out rather than duplicated so "c11" and
   "c11_file" cannot again silently drift apart the way they already once
   did (see "run_c11_file"'s own note). *)
(* The antiquotation actions chained below are "Context.generic ->
   Context.generic" (C11_Env.thy's own note on "type_antiq_fun0" explains why),
   so folding them must happen at that level, not plain "theory" - but the
   final result here is unwrapped straight back to plain "theory" via
   "Context.theory_of": "store_root"'s own state lives entirely inside the
   "theory" value itself, so this loses nothing.

   An earlier version of this function, and of "run_c11"/"run_c11_file"
   below, instead stayed at "Context.generic" all the way out and routed
   their own outermost lift through "Toplevel.theory'" with a "presentation"
   slot attached, specifically so a "text" antiquotation's real
   "Document_Output.output_document" result could reach the generated
   document. That does not work: confirmed against "Pure/Thy/
   document_output.ML"'s own "segment_content"/"output_command" that a
   command's presentation ("Toplevel.output_of") is only ever consulted for
   commands whose keyword *kind* is "document_heading"/"document_body"/
   "document_raw" (\<^ML>\<open>Keyword.is_document\<close>, "Pure/Isar/keyword.ML") - a
   fixed, closed set that a "thy_decl" command such as "c11"/"c11_file" can
   never belong to, since "thy_decl" is what lets it mutate "cenv" at all.
   Not a missing wiring step - a hard mutual exclusion in Isabelle/Pure
   itself (and, it turns out, the reason the original Isabelle/C's own
   "text" inner-antiquotation is byte-identical to its own "ML" one instead
   of doing real document output - the same wall, confirmed by inspection,
   not merely inferred). The Manual's own Limitations section (\<open>\<section>4\<close>)
   documents this. *)
(* The last step is the semantic-backend hook (CEnv.get_backend, "setup_backend"
   below): a function from the parsed root and the theory the root has just
   been stored into to a theory, "K I" unless a backend has been installed. It
   runs *after* the root is stored and reported (so the theory it receives
   already contains the stored AST), and only for "c11"/"c11_file" - the
   commands whose input is a genuine compilation unit. *)
fun full_eval_and_store root text thy =
    let
      val (thy', antiq_evals) = AnaEval.analyse_and_eval root thy
      val sorted_evals =
        sort (fn ((l1, _), (l2, _)) => Int.compare (l1, l2)) antiq_evals
      val context_for_store =
        fold (fn (_, f) => f) sorted_evals (Context.Theory thy')
      val thy_for_store = Context.theory_of context_for_store
      val (key, thy'') = store_root root text thy_for_store
      val _ = writeln (string_of_root root ^ "  [stored as " ^ key ^ "]")
    in get_backend thy'' root thy'' end

(* "full_eval_and_store" (above) and this no longer share one function under
   a boolean flag the way they once did: after the antiquotation-handler
   generalization (C11_Env.thy), the two paths genuinely differ in what they
   return ("Context.generic" vs plain "theory"), not just in whether they
   chain antiquotation actions - "run_c11"/"run_c11_file" (below) call
   "full_eval_and_store" directly instead. This keeps exactly its own former
   "full_eval = false" body: "c11_ident"/"c11_expr"/"c11_statement" still
   never chain antiquotation actions onto the stored theory (a standalone
   fragment is a syntax check, not a genuine compilation unit - see the
   Manual's own note on this), so "theory -> theory" is still all they need. *)
fun run_c11_kind check kind_name cmd_name source thy =
    let
      val ctxt = Proof_Context.init_global thy
      val res = C11_Parse.parse_loud ctxt source
    in
      case res of
        NONE => error (cmd_name ^ ": no result")
      | SOME root =>
          let
            val root = require_kind check kind_name cmd_name root
            val _ = AnaEval.analyse_and_eval root thy
            val (key, thy'') = store_root root (Input.text_of source) thy
            val _ = writeln (string_of_root root ^ "  [stored as " ^ key ^ "]")
          in thy'' end
    end

fun run_c11 source thy =
    let
      val ctxt = Proof_Context.init_global thy
      val res = C11_Parse.parse_loud ctxt source
    in
      case res of
        NONE => error "c11: no result"
      | SOME root0 =>
          let val root = require_kind is_units "translation unit" "c11" root0
          in full_eval_and_store root (Input.text_of source) thy end
    end

val _ = Outer_Syntax.command @{command_keyword "c11"}
        "Syntax check a C11 translation unit and store its AST"
        (Parse.input
         Parse.cartouche >> (fn source => Toplevel.theory (run_c11 source)))

fun run_c11_ident source = run_c11_kind is_id "identifier" "c11_ident" source

val _ = Outer_Syntax.command @{command_keyword "c11_ident"}
        "Syntax check a bare C11 identifier and store its AST"
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_ident source)))

fun run_c11_expr source = run_c11_kind is_expr "expression" "c11_expr" source

val _ = Outer_Syntax.command @{command_keyword "c11_expr"}
        "Syntax check a C11 expression and store its AST"
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_expr source)))

fun run_c11_statement source =
  run_c11_kind is_stmt "statement" "c11_statement" source

val _ = Outer_Syntax.command @{command_keyword "c11_statement"}
        "Syntax check a C11 statement and store its AST"
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_statement source)))

(* Isabelle_C's counterpart is "C_file \<open>path\<close>". Resources.parse_file/
   Token.file_source are the same Isabelle/Pure building blocks the built-in
   ML_file/SML_file commands use (see Pure/ML/ml_file.ML): the path is
   resolved relative to this theory's master directory, and the resulting
   Input.source carries correct file positions (so parse errors point at
   the actual file/line/column, not at the command invocation). Note the
   keyword kind below: "c11_file" is declared "thy_load" (a specialised
   "thy_decl"), not "diag" - Resources.parse_file's file-dependency
   resolution (so `isabelle build` re-checks this theory when the file
   changes) is only actually wired up by Isabelle's command-span scanner
   for thy_load-kind commands (matching how ML_file/SML_file/external_file
   are themselves declared in Pure.thy); under "diag" the file is never
   read, silently. "c11"/"c11_ident"/"c11_expr"/"c11_statement" are "thy_decl"
   for a related but different reason: each mutates CEnv's data (persistent
   theory-level state, via store_root below), and "diag" - Isabelle's kind for
   read-only, disposable diagnostic commands - does not reliably thread such
   mutations into the following command's starting theory the way "thy_decl"
   does. Only the "_reject" variants, which store nothing, stay "diag". Like
   "c11", "c11_file" is reserved for a whole translation unit - and, exactly
   like "c11", should chain its antiquotation actions onto the stored
   theory: an external file is just as much a genuine compilation unit as an
   inline "c11 \<open>...\<close>" one, so it needs the same declaration/use hyperlinking
   and antiquotation handling. This was originally missed here - "run_c11_file"
   called neither "analyse_and_eval" nor "full_eval_and_store" at all, so a
   file read via "c11_file" got no hyperlinking whatsoever, unlike every
   other accepting command - now fixed by routing through the same
   "full_eval_and_store" "run_c11" (the plain "c11" command) itself uses.

   Ported for Isabelle2026: "Resources.provide_file"/"provide_file'" (a
   digest-based "this file has now genuinely been read" bookkeeping step,
   raising an error on a duplicate use of the same source path within one
   theory) no longer exist - "Token.file" itself dropped its own "digest"
   field, and upstream's own "Pure/ML/ml_file.ML" simply stopped calling the
   analogous step too (confirmed by diffing it against the Isabelle2025-2
   version - the call was deleted outright, with nothing replacing it, not
   renamed), so this command no longer calls it either. The file dependency
   itself is unaffected - it was always established by the "thy_load"
   command-span scanner (see above), not by this now-removed step. *)
fun run_c11_file get_file thy =
    let
      val file = get_file thy
      val source = Token.file_source file
      val ctxt = Proof_Context.init_global thy
      val res = C11_Parse.parse_loud ctxt source
    in
      case res of
        NONE => error "c11_file: no result"
      | SOME root =>
          let val root =
            require_kind is_units "translation unit" "c11_file" root
          in full_eval_and_store root (Input.text_of source) thy end
    end

val _ = Outer_Syntax.command @{command_keyword "c11_file"}
        "Read and syntax-check an external C11 source file, and store its AST"
        (Resources.parse_file >> (fn get_file =>
                                  Toplevel.theory (run_c11_file get_file)))

(* "c11_predef [header] \<open>decl_list\<close>" gives a real \<^emph>\<open>basic\<close> functionality
   (the user's own word - see the design discussion this responds to): a way
   to tell this fragment about the usual global variables/macro-definitions/
   function prototypes a real "#include <header>" would bring into scope.
   Unlike an ordinary "c11" block, walking "decl_list" here does \<^emph>\<open>not\<close>
   itself register any declared name into "cenv"'s "idents"/"types" - it
   only captures the walk's own effect (a plain "cenv -> cenv" function) and
   registers \<^emph>\<open>that\<close> under "header" in "cenv"'s "predefined_envs"
   (\<^verbatim>\<open>C11_Env.thy\<close>). A later \<open>#include <header>\<close>, anywhere this "cenv" is in
   scope, is what actually applies it (\<open>AnaEval.walk_pp_directive\<close>'s
   \<open>CPPInclude\<close> case) - matching real C, where a header's declarations are
   only in scope once it is genuinely included, not merely known about
   somewhere in the build. "header" is a plain label (a "name" token, so a
   dotted form like "stdio.h" parses directly as a "long_ident" - no quoting
   needed) doubling as the "predefined_envs" key; \<open>#include <stdio.h>\<close>
   triggers exactly the effect registered under the label \<open>stdio.h\<close>, and a
   header \<open>c11_predef\<close> never declared anywhere in scope leaves \<open>#include\<close>
   a no-op, exactly as before. "decl_list" is parsed and walked exactly like
   an ordinary "c11" translation unit's own declarations would be (so
   struct/union/enum tags and enum constants register too, once actually
   included) - with one added restriction: a function \<^emph>\<open>definition\<close> (a real
   body, not just a prototype) is rejected outright, since "c11_predef" is
   for declaring an interface, never an implementation, matching "no
   implementations" in the design discussion.

   "typedef" is now supported (\<^verbatim>\<open>C11_Parser.thy\<close>'s "C11_Typedefs" - real
   lexer feedback, registering a "typedef"'d name so a later use of it is
   lexed as "TYPEDEF_NAME"), so "setjmp.h" and "stdarg.h" can be declared
   faithfully, including the genuine glibc array-typedef shape of "jmp_buf"
   itself: "c11_predef [setjmp.h] \<open>typedef struct __jmp_buf_tag { ... }
   jmp_buf[1]; int setjmp(jmp_buf env); ...\<close>". Two narrow, documented
   limitations remain, both in "C11_Typedefs"'s own note in
   \<^verbatim>\<open>C11_Parser.thy\<close>: a typedef'd name used as the *literal next* token
   right after its own ";" is not recognized (the lexer may already have
   fetched that token as plain "IDENTIFIER" as required lookahead before
   registration runs); and once registered, a name stays a typedef name for
   the rest of the session, so it cannot be redeclared as an unrelated,
   fresh typedef later (matching, not violating, real C's own restriction
   against redeclaring a typedef name). *)
fun reject_predef_implementations header (C_Ast.Units us) =
      List.app (fn C_Ast.CTranslUnit (eds, _) =>
                    List.app (fn C_Ast.CFDefExt
                              (C_Ast.CFunDef (_, _, _, _, ni)) =>
                                  error ("c11_predef " ^ quote header ^
                                         (": function definitions are not " ^
                                          "allowed here, only ") ^
                                         "prototypes (no \"{ ... }\" body)" ^
                                         Position.here
                                           (C_Ast.pos_of_NodeInfo ni))
                                | _ => ())
                      eds)
        us
  | reject_predef_implementations _ _ =
      () (* unreachable: "root" is already known to be "Units" *)

fun run_c11_predef (header, header_pos) source thy =
    let
      (* Self-referential entity markup at the header-name token's own
         position, exactly like an ordinary declaration ("report_decl") -
         gives "c11_predef [stdio.h] ..." itself a hyperlink target for a
         later "#include <stdio.h>" to resolve to (C11_AnaEval.thy's
         "walk_pp_directive"). *)
      val _ = AnaEval.report_decl "C11 predefined header" header header_pos
      val ctxt = Proof_Context.init_global thy
      val res = C11_Parse.parse_loud ctxt source
    in
      case res of
        NONE => error ("c11_predef " ^ quote header ^ ": no result")
      | SOME root0 =>
          let
            val root =
              require_kind is_units "translation unit"
                ("c11_predef " ^ quote header) root0
            val _ = reject_predef_implementations header root
            val us = case root of C_Ast.Units us => us
                       | _ => error
                           ("c11_predef: unreachable, require_kind already " ^
                            "checked is_units")
            (* The reusable effect a later "#include <header>" applies (see the
               note above): re-walks "us" fresh against whatever "cenv" is
               passed in, exactly the way "analyse_and_eval"'s own "Units"
               case does - antiquotation actions, if any, are discarded here
               too (a predef fragment is not expected to carry executable
               antiquotations; "decl_list" is declarations only). *)
            fun effect cenv0 =
              #1 (fold (fn tu => fn (cenv, acc) =>
                          let val (cenv', acts) =
                            AnaEval.walk_translation_unit cenv [root] tu
                          in (cenv', acc @ acts) end)
                    us (cenv0, []))
            (* Run once now, purely so this block's own declarations get the
               usual PIDE reporting (hyperlinking, hovering) - the resulting
               "cenv" is discarded, matching that "c11_predef" itself never
               changes "idents"/"types". *)
            val _ = effect (CEnv.get (Context.Theory thy))
            val (key, thy') =
              store_root root (Input.text_of source)
                (CEnv.store_predefined_env (header, header_pos, effect) thy)
            val _ = writeln
              (string_of_root root ^ "  [predefined as " ^ quote header ^
                              ", stored as " ^ key ^ "]")
          in thy' end
    end

val _ = Outer_Syntax.command @{command_keyword "c11_predef"}
        ("Declare a fragment of predefined C11 global " ^
         "variables/macros/function prototypes")
        (Parse.$$$ "[" |-- Parse.position
         Parse.name --| Parse.$$$ "]" -- Parse.input Parse.cartouche
          >> (fn (header, source) =>
              Toplevel.theory (run_c11_predef header source)))

(* Every "c11"-family command threads "cenv" (C11_Env.thy) through the theory
   exactly like any other persistent, per-theory Isabelle state - the same idiom
   a simp-set or a Named_Theorems collection uses - which is what lets
   "c11"/"c11_file"/... be freely interleaved with arbitrary Isar content
   (definitions, proofs, plain text) and still resolve a name used in one
   fragment back to its declaration in an earlier one, however much unrelated
   material sits between them. That accumulation is the point, not a bug - but
   it also means "cenv" only ever grows across a theory, with no built-in notion
   of "start this section fresh". "set_cenv_default"/ "reset_cenv" give a theory
   explicit control over that: "set_cenv_default" nominates whatever "cenv"
   holds right now as the snapshot a later "reset_cenv" restores - called once,
   early (e.g. right after C11_AnaEval.thy's own antiquotation handlers are
   registered, so \<open>@setup\<close>/\<open>@requires\<close>/ \<open>\<dots>\<close>-style tags still resolve after a
   reset), it marks "this is what a fresh start looks like here"; called again
   later (e.g. once a theory has also predefined the headers it wants known by
   default, such as \<open>stdio.h\<close>), it moves that baseline forward. "reset_cenv"
   alone, with no prior "set_cenv_default" anywhere in scope, resets to
   "CEnv.empty_cenv" - a plain, if less useful, fallback rather than an error,
   so it is always safe to call. Neither command touches "Ast_Store" (every AST
   parsed so far stays retrievable via "CEnv.get_ast" - only the *symbolic
   environment* used for hyperlinking/member-/type-chasing is reset or
   re-baselined), and neither is itself a "c11"-family parsing command - both
   take no C source at all, only mutating "cenv" (and so, like "c11_predef", are
   "thy_decl", not "diag" - see the note on that distinction above).

   Deliberately does *not* touch "C11_Typedefs.names" (C11_Parser.thy) - the
   lexer's own, separate "a name has, at some point, been typedef'd" table,
   consulted *during parsing itself* (before any "cenv" produced by that
   parse even exists) to decide whether an identifier lexes as
   "TYPEDEF_NAME". That table is documented there as "deliberately never
   reset" for its own reasons (matching this project's single, shared,
   non-reentrant lexer state), and resetting "cenv" does not, and cannot
   retroactively, change how already-lexed - or any future - source text is
   tokenized. A real, narrow consequence: after "reset_cenv" forgets a
   "typedef"'d name symbolically, a *later* declaration reusing that exact
   name as an ordinary variable/parameter still lexes as "TYPEDEF_NAME", not
   "IDENTIFIER" - "cenv" and the lexer's typedef table are two independent
   pieces of state with two different lifetimes, and only the former is
   what "reset_cenv" is about. *)
fun report_cenv_size label thy =
    let val CEnv.mk {idents, types, ...} = CEnv.get (Context.Theory thy)
    in writeln
      (label ^ ": " ^ Int.toString (Symtab.fold (K (fn n => n + 1)) idents 0) ^
                " ident(s), "
                  ^ Int.toString (Symtab.fold (K (fn n => n + 1)) types 0)
                    ^ " type(s)") end

val _ = Outer_Syntax.command @{command_keyword "set_cenv_default"}
        "Nominate the current cenv as the snapshot a later reset_cenv restores"
        (Scan.succeed (Toplevel.theory (fn thy =>
          let val thy' = CEnv.set_cenv_default thy
            in report_cenv_size "set_cenv_default" thy'; thy' end)))

val _ = Outer_Syntax.command @{command_keyword "reset_cenv"}
        ("Reset cenv to the snapshot set_cenv_default last nominated (or " ^
         "empty_cenv, if none yet)")
        (Scan.succeed (Toplevel.theory (fn thy =>
          let val thy' = CEnv.reset_cenv thy |> Doc_Listing.new_epoch
            in report_cenv_size "reset_cenv" thy'; thy' end)))

(* "setup_backend \<open>f\<close>" installs the semantic backend that "full_eval_and_store"
   runs at the end of every "c11"/"c11_file" (see "CEnv.get_backend",
   C11_Env.thy): "f" is an ML expression of type "Position.T C_Ast.root ->
   theory -> theory", evaluated exactly like the argument of Isabelle's own
   "setup" command (Isar_Cmd.setup, Pure/Isar/isar_cmd.ML) - and, like that
   command, taken as embedded ML source. The default, in force until the first
   "setup_backend", is "K I"; "setup_backend \<open>K I\<close>" restores it. The installed
   function lives in the theory's context and is inherited by later theories, so
   a semantic backend is installed once, at the top of the theory that wants it.
   *)
fun setup_backend source =
  ML_Context.expression (Input.pos_of source)
    (ML_Lex.read "Theory.setup (CEnv.set_backend (" @ ML_Lex.read_source source
     @ ML_Lex.read "))")
  |> Context.theory_map

val _ = Outer_Syntax.command @{command_keyword "setup_backend"}
        "Install the semantic backend run at the end of every c11/c11_file"
        (Parse.ML_source >> (Toplevel.theory o setup_backend))

(* "c11_export_h"/"c11_export_c" - the export counterpart to "c11"/"c11_file"'s
   own storing: every accepting command (\<open>c11\<close>, \<open>c11_file\<close>, \<open>c11_ident\<close>,
   \<open>c11_expr\<close>, \<open>c11_statement\<close>) reports its own store key ("[stored as
   \<open>...\<close>]", above) but otherwise leaves the parsed AST sitting inert in
   "CEnv.Ast_Store" - there was, until now, no way to get genuine C source
   text back out of it. These two commands do exactly that: given one or
   more of those store keys, they look each one up via "CEnv.get_ast",
   render it back to C source text with "C_Ast.pp_root" (the same
   pretty-printer this theory's own \<open>string_of_root\<close>, above, deliberately
   does *not* attempt to be - "pp_root" is the real one, in "c11_ast.ML"), and
   concatenate the results into a single ".h"/".c" file - "c11_export_h" and
   "c11_export_c" share one implementation ("run_c11_export"), differing
   only in the file suffix appended to the given path, exactly mirroring how
   the two file extensions are the only difference between the two commands'
   own contracts. The path is resolved relative to this theory's master
   directory (\<^ML>\<open>Resources.master_directory\<close>), the same building block
   "c11_file" itself uses to resolve *its* own path argument, just for
   writing instead of reading.

   Deliberately dumb, not smart: no filtering by root shape (a stored
   section may be a whole translation unit, but - since "c11_ident"/
   "c11_expr"/"c11_statement" also call "store_root" - could equally be a
   bare identifier/expression/statement; "pp_root" already handles every
   case uniformly, and it is entirely the caller's own choice which stored
   sections make sense to export into a ".h" versus a ".c" - exactly as it
   is already the caller's choice, via "c11_predef" \<open>\<section>3\<close>, which sections
   only ever declare an interface), and no automatic separation of
   declarations from definitions the way a real "split this into a header
   and an implementation" tool would: both commands render the very same
   text for the very same key, the only difference is which of the two
   files it lands in. Matches this project's usual "small, self-contained
   demonstrator" bar (\<open>\<section>2.5\<close>'s own note on the standard antiquotations)
   rather than attempting a production-grade C project generator.

   The optional "[verbatim]" modifier switches the rendering from
   "C_Ast.pp_root" to the section's own original source text, stored
   alongside its AST for exactly this purpose ("CEnv.get_source",
   "C11_Env.thy"'s own "Source_Store" - written once, in "store_root", from
   "Input.text_of" at every "c11"/"c11_file"/"c11_ident"/"c11_expr"/
   "c11_statement"/"c11_predef" call site, so it is always present whenever
   "get_ast" is): this project's own pretty-printer is admittedly "simple"
   (\<^verbatim>\<open>c11_ast.ML\<close>'s own doc comment on "pp_root") - a fixed two-space
   indent, no attempt at preserving the author's own layout, comments, or
   \<open>@tag \<open>...\<close>\<close> antiquotations (those are stripped away during parsing, not
   part of the AST at all) - so a user who cares about a specific
   indentation, or wants their own comments to survive into the exported
   file, asks for their own text back verbatim instead. *)
fun run_c11_export suffix (verbatim, path, keys) thy =
    let
      val out_path =
        Path.append (Resources.master_directory thy)
          (Path.explode (path ^ suffix))
      fun text_of key =
        if verbatim
        then
          (case CEnv.get_source key thy of
             SOME text => text
           | NONE => error ("no stored c11 section named " ^ quote key ^
                             (" (expected one of the \"[stored as ...]\" " ^
                              "keys c11/c11_file/\<dots> report)")))
        else
          (case CEnv.get_ast key thy of
             SOME root => C_Ast.pp_root root
           | NONE => error ("no stored c11 section named " ^ quote key ^
                             (" (expected one of the \"[stored as ...]\" " ^
                              "keys c11/c11_file/\<dots> report)")))
      val _ = File.write out_path
        (space_implode "\n\n" (map text_of keys) ^ "\n")
      val _ = writeln
        ("Exported " ^ Int.toString (length keys) ^ " section(s) to " ^
                        Path.print out_path)
    in thy end

val export_args =
  Scan.optional
    (Parse.$$$ "[" |-- Parse.$$$ "verbatim" --| Parse.$$$ "]" >> K true)
      false --
    Parse.path -- (Parse.$$$ "exports" |-- Parse.!!! (Scan.repeat1
        Parse.string))
  >> (fn ((verbatim, path), keys) => (verbatim, path, keys))

val _ = Outer_Syntax.command @{command_keyword "c11_export_h"}
        "Export the given stored c11 section(s) as C source text into a .h file"
        (export_args >> (fn args => Toplevel.theory (run_c11_export ".h" args)))

val _ = Outer_Syntax.command @{command_keyword "c11_export_c"}
        "Export the given stored c11 section(s) as C source text into a .c file"
        (export_args >> (fn args => Toplevel.theory (run_c11_export ".c" args)))

(* The reject commands parse with "C11_Parse.parse_quiet" (C11_Parser.thy): the
   library's error callback "print_error" reports PIDE error markup before
   raising, and the exception it raises cannot reliably be caught by identity
   across the SML sandbox boundary, so a private, silent error callback raises a
   *locally declared* exception ("C11_Parse.Rejected") that is caught by
   construction, and no spurious error markup is left on rejected
   (expected-to-fail) input. *)
fun parse_source_quiet ctxt source = C11_Parse.parse_quiet ctxt source

(* Shared by every reject command: a fragment is correctly rejected either
   by a genuine parse failure, or by parsing successfully as the *wrong*
   shape ("check" then returns false on the SOME branch). Never touches
   the AST store - a rejected fragment has nothing to store. *)
fun run_c11_kind_reject check kind_name source thy =
    let
      val ctxt = Proof_Context.init_global thy
      (* A "_reject" fragment is never a genuine declaration: "parse_quiet"
         never merges the typedef names of its parse into the session's set (see
         "C11_Parse"). *)
      val rejected =
        (case parse_source_quiet ctxt source of
           SOME root => not (check root)
         | NONE => true)
          handle C11_Parse.Rejected _ => true
      val _ =
        if rejected
        then writeln
          ("OK: malformed input was correctly rejected as a " ^ kind_name ^ ".")
        else error   (("Malformed-input test FAILED: the parser unexpectedly " ^
                       "accepted this as a ") ^
                       kind_name ^ ".")
    in thy end

fun run_c11_reject source =
  run_c11_kind_reject is_units "translation unit" source

val _ = Outer_Syntax.command @{command_keyword "c11_reject"}
        ("Check that a C11 fragment is correctly rejected (error-recovery / " ^
         "malformed-input tests)")
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_reject source)))

fun run_c11_ident_reject source = run_c11_kind_reject is_id "identifier" source

val _ = Outer_Syntax.command @{command_keyword "c11_ident_reject"}
        "Check that a fragment is correctly rejected as a C11 identifier"
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_ident_reject source)))

fun run_c11_expr_reject source = run_c11_kind_reject is_expr "expression" source

val _ = Outer_Syntax.command @{command_keyword "c11_expr_reject"}
        "Check that a fragment is correctly rejected as a C11 expression"
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_expr_reject source)))

fun run_c11_statement_reject source =
  run_c11_kind_reject is_stmt "statement" source

val _ = Outer_Syntax.command @{command_keyword "c11_statement_reject"}
        "Check that a fragment is correctly rejected as a C11 statement"
        (Parse.input
         Parse.cartouche >> (fn source =>
                             Toplevel.theory (run_c11_statement_reject source)))

end (* local open *)
\<close>

text\<open>Four small, genuinely representative predefined-header fragments
  (\<open>c11_predef\<close>, above) - the common, non-\<open>FILE\<close>-taking parts of \<open>stdio.h\<close>
  (\<open>fopen\<close>/\<open>fprintf\<close> and friends need \<open>FILE\<close>, out of scope), all of
  \<open>stdlib.h\<close>'s allocation/exit/conversion functions, \<open>errno.h\<close>'s \<open>errno\<close>
  plus two error-code constants, and \<open>assert.h\<close>'s \<open>assert\<close> (written here as
  this fragment's simplified, single-expression \<open>#define\<close>, so it registers
  and type-checks as a call, not with real assertion-failure semantics,
  which would need a statement, not an expression) - declared here, in
  \<^verbatim>\<open>C11.thy\<close> itself rather than in the test suite, precisely so
  \<open>set_cenv_default\<close> (also above) can nominate the \<open>cenv\<close> that results -
  standard antiquotation handlers already registered by \<^verbatim>\<open>C11_AnaEval.thy\<close>,
  plus these four headers' own reusable \<open>#include\<close> effects, with \<open>idents\<close>/
  \<open>types\<close> themselves still empty (\<open>c11_predef\<close> never touches those
  directly - only a later \<open>#include\<close> does) - as \<^emph>\<open>the\<close> default baseline
  every downstream theory importing \<^verbatim>\<open>C11.thy\<close> gets for free, and that a
  \<open>reset_cenv\<close> anywhere in such a theory returns to.\<close>
c11_predef [stdio.h] \<open>
int printf(const char *format, ...);
int putchar(int c);
int getchar(void);
int puts(const char *s);
\<close>

c11_predef [stdlib.h] \<open>
void *malloc(unsigned long size);
void *calloc(unsigned long nmemb, unsigned long size);
void *realloc(void *ptr, unsigned long size);
void free(void *ptr);
void exit(int status);
void abort(void);
int atoi(const char *nptr);
double atof(const char *nptr);
\<close>

c11_predef [errno.h] \<open>
extern int errno;
#define EDOM 33
#define ERANGE 34
\<close>

c11_predef [assert.h] \<open>
#define assert(expr) expr
\<close>

subsection\<open>The Document Antiquotation \<open>@{c11 [options] "<text>"}\<close>\<close>

text\<open>
  The antiquotation sets a fragment of C11 in a document with the layout of a program listing
  (see \<^verbatim>\<open>Isabelle_Lex-Yacc/Doc_Listing.thy\<close> for the options \<open>display\<close>, \<open>checking_level\<close>,
  \<open>numbering\<close>, \<open>size\<close>, \<open>indent\<close> and
  \<open>margin\<close>, and for the layout). What belongs to C11 is here: the lexical
  description (the C keywords (including those of C11), the comments (\<open>/* */\<close> and \<open>//\<close>) and the strings and characters; the preprocessor lines are set as they stand) and the reading of the text: with \<open>checking_level\<close> 1 as a translation unit, a statement, an expression or a name, whatever the text is (the one grammar of C11 decides);
  with 2 the analysis of \<^verbatim>\<open>C11_AnaEval.thy\<close> runs on the environment of the theory
  (\<open>cenv\<close>) and its result is dropped (the actions of the antiquotations of the text are not run).
  \<open>reset_cenv\<close> starts the numbering of the lines afresh.
\<close>
ML\<open>
structure C11_Listing =
struct

val keywords =
  [
    "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary",
    "_Noreturn", "_Static_assert", "_Thread_local", "__func__", "auto", "break", "case",
    "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float",
    "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void",
    "volatile", "while"
  ]

val lang : Doc_Listing.lang =
  {keyword = Doc_Listing.keywords_of keywords,
   word_start = Doc_Listing.is_word_start, word_char = Doc_Listing.is_word_char,
   line_comments = ["//"], line_start_comments = [],
   block_comments = [("/*", "*/")], nested = false,
   quotes = [{quote = "\"", escape = "\\", multiline = false},
            {quote = "'", escape = "\\", multiline = false}]}

fun check {context} ctxt source =
  let
    val root =
      (case C11_Parse.parse_with false (fn st => Lex_yacc_state.print_error (#base st)) ctxt source of
         SOME root => root
       | NONE => error "c11: no result")
    val _ =
      if context then ignore (AnaEval.analyse_and_eval root (Proof_Context.theory_of ctxt))
      else ()
  in C_Ast.pp_root root end

end
\<close>

setup\<open>
  Doc_Listing.setup {name = "c11", lang = C11_Listing.lang, check = C11_Listing.check}
\<close>

set_cenv_default

end
