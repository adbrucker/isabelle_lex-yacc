(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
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


section \<open>An Adapter: Re-entrant Parsers on the AFP's Isabelle/Lex-Yacc\<close>

theory LexYacc_State
  imports "Isabelle_Lex-Yacc.LexYacc"
  keywords "ml_lex_yacc_state" :: thy_decl
begin

text \<open>
  The front-ends of the toolkit generate their lexers and parsers with \<^verbatim>\<open>ml_lex_yacc\<close>, in its
  \<^emph>\<open>re-entrant\<close> variant: every parse has a state object of its own (the source, the context and
  the position table), handed to the lexer and to the parser as their \<^verbatim>\<open>%arg\<close>, and nothing is
  shared between parses. Isabelle checks commands, and in a build whole theories, in parallel; a
  parser that keeps one process-wide state (\<^verbatim>\<open>Isabelle_lex_yacc\<close> of the library) mixes up the
  states of two concurrent parses.

  The AFP's \<^verbatim>\<open>Isabelle_Lex-Yacc\<close> has no re-entrant variant yet. This theory adds it on top of the
  library, unchanged:
  \<^item> \<^verbatim>\<open>Lex_yacc_state\<close>, the per-parse state and its driver loop (pure Isabelle/ML, made visible to
    the generated SML code by \<^verbatim>\<open>SML_import\<close>);
  \<^item> the command \<^verbatim>\<open>ml_lex_yacc_state\<close>, the library's \<^verbatim>\<open>ml_lex_yacc\<close> with the state wired in: the
    lexer header and the linking come from \<^verbatim>\<open>Lex_yacc_state\<close>, and the lexer and the parser get the
    \<^verbatim>\<open>%arg\<close> declarations. It takes the same specification blocks and the options \<^verbatim>\<open>verbose\<close>,
    \<^verbatim>\<open>no_reflect\<close>, \<^verbatim>\<open>no_linking\<close>, \<^verbatim>\<open>lex_only\<close> and \<^verbatim>\<open>yacc_only\<close>; \<^verbatim>\<open>expert\<close> is rejected (an expert
    supplies their own header and linking), \<^verbatim>\<open>state\<close> is accepted and redundant.

  A command cannot be redefined in Isabelle, hence the new name instead of an option
  \<^verbatim>\<open>[state]\<close> of \<^verbatim>\<open>ml_lex_yacc\<close>. Generation (not parsing) still runs under the library's global
  lock \<^verbatim>\<open>global_lex_yacc_lock\<close>, as \<^verbatim>\<open>ml_lex_yacc\<close> does, since ML-Lex and ML-Yacc keep global state
  while they generate.

  The code below is a copy of the patch that adds \<^verbatim>\<open>ml_lex_yacc [state]\<close> to the library itself
  (\<^verbatim>\<open>Lex_yacc_state\<close> in \<^verbatim>\<open>YaccLib.thy\<close>, the parameter \<^verbatim>\<open>state\<close> of \<^verbatim>\<open>MlLexYacc.generate\<close> in
  \<^verbatim>\<open>LexYacc.thy\<close>), kept literally identical so that the two can be compared with \<^verbatim>\<open>diff\<close>. Once the
  patch is in the library, this theory reduces to the command \<^verbatim>\<open>ml_lex_yacc_state\<close> as a synonym of
  \<^verbatim>\<open>ml_lex_yacc [state]\<close>.
\<close>

subsection \<open>The Per-Parse State\<close>

ML\<open>
(* ---------------------------------------------------------------------------
   Per-parse state.

   "Isabelle_lex_yacc" above keeps *one* process-wide state (source, context) and so cannot
   serve two parses at the same time; Isabelle runs commands (and, in a build, whole theories)
   in parallel, so two concurrent parses interleave their state and fail with spurious
   errors. "Lex_yacc_state" is the re-entrant alternative: every parse creates its own state
   object ("init"), hands it to the lexer (ML-Lex "%arg") and to the parser (ML-Yacc "%arg"),
   and nothing is shared between parses. It is opt-in: "ml_lex_yacc [state]" (LexYacc.thy)
   generates a lexer/parser pair that uses it; everything else is unchanged.

   Position lookup. ML-Lex's "yypos" is the 0-based index, in the *characters of the text
   handed to the lexer*, of the first character of a match. A source may contain symbols that
   are several characters long (e.g. "\<le>", 4 characters, one symbol), so the lookup table
   has one entry per character, each carrying the position of the symbol it belongs to, plus
   one final entry for the end of the text. It is computed once in "init" (the global
   "Isabelle_lex_yacc.get_pos" recomputes it on every call).
   --------------------------------------------------------------------------- *)

signature LEX_YACC_STATE =
sig
  type T
  type pos = Position.T
  val init: Proof.context -> Input.source -> T
  val source_of: T -> Input.source
  val context_of: T -> Proof.context
  val text_of: T -> string
  val get_pos: T -> int -> Position.T
  val report_token: T -> int * int * Markup.T * string * string -> unit
  val tok: T -> int * string * Markup.T * string * string * (Position.T * Position.T -> 'a) -> 'a
  val tok_val: T -> int * string * Markup.T * string * string * ('a * Position.T * Position.T -> 'b) * 'a -> 'b
  val print_error: T -> string * Position.T * Position.T -> 'a
  val parse_source:
    (int * 'a * (string * Position.T * Position.T -> 'b) * 'c -> 'd * 'e) ->
      ((int -> string) -> 'f -> 'a) -> ('e -> 'g * 'a) -> ('g * 'h -> bool) ->
      (Position.T * Position.T -> 'h) -> T -> 'f -> 'c -> 'd
  val header: unit -> string
  val linker: string -> string
end

structure Lex_yacc_state: LEX_YACC_STATE =
struct

type pos = Position.T

datatype T = State of {source: Input.source, ctxt: Proof.context, text: string, pos_vec: Position.T vector}

fun init ctxt source =
  let
    val syms = Input.source_explode source
    val text = Symbol_Pos.content syms
    (* one entry per character of "text", then the end position *)
    val per_char = maps (fn (s, p) => replicate (size s) p) syms
    val end_pos =
      (case try List.last syms of
         NONE => Input.pos_of source
       | SOME (s, p) => Position.symbol s p)
  in State {source = source, ctxt = ctxt, text = text, pos_vec = Vector.fromList (per_char @ [end_pos])} end

fun source_of (State {source, ...}) = source
fun context_of (State {ctxt, ...}) = ctxt
fun text_of (State {text, ...}) = text

fun get_pos (State {pos_vec, ...}) yypos =
  Vector.sub (pos_vec, Int.min (Int.max (0, yypos), Vector.length pos_vec - 1))

fun report_token st (start_idx, len, markup, token_type, token_sort) =
  if 0 < len then
    let
      val p = Position.range_position (Position.range (get_pos st start_idx, get_pos st (start_idx + len)))
      val ctxt = context_of st
    in
      Context_Position.report ctxt p markup;
      Context_Position.report_text ctxt p Markup.typing token_type;
      Context_Position.report_text ctxt p Markup.sorting token_sort
    end
  else ()

fun tok st (yypos, yytext, markup, typ, sort, cons) =
  let
    val p = get_pos st yypos
    val p' = get_pos st (yypos + String.size yytext)
    val _ = report_token st (yypos, String.size yytext, markup, typ, sort)
  in cons (p, p') end

fun tok_val st (yypos, yytext, markup, typ, sort, cons, value) =
  let
    val p = get_pos st yypos
    val _ = report_token st (yypos, String.size yytext, markup, typ, sort)
  in cons (value, p, p) end

(* line and column (1-based, within the source text) of the first character at position "p" *)
fun get_line_col (State {pos_vec, text, ...}) p =
  let
    val target = Position.offset_of p
    fun same pos = (case (Position.offset_of pos, target) of (SOME o1, SOME o2) => o1 = o2 | _ => false)
    fun find i = if i >= size text orelse same (Vector.sub (pos_vec, i)) then i else find (i + 1)
    val limit = find 0
    fun scan i line col =
      if i >= limit then (line, col)
      else if String.sub (text, i) = #"\n" then scan (i + 1) (line + 1) 1
      else scan (i + 1) line (col + 1)
  in scan 0 1 1 end

fun print_error st (s, p: Position.T, p') =
  let
    val start_line = the_default 1 (Position.line_of (Input.pos_of (source_of st)))
    val _ = Position.report (Position.range_position (Position.range (p, p'))) Markup.error
    val (local_line, col) = get_line_col st p
    val abs_line = start_line + local_line - 1
  in
    error ("Parse Error at line " ^ Int.toString abs_line ^
           ", column " ^ Int.toString col ^ ": " ^ s ^ Position.here p)
  end

(* The driver loop of "Isabelle_lex_yacc.parse_source", with the lexer and parser arguments
   ("lex_arg", "parser_arg" - usually the very same state object) passed explicitly. *)
fun parse_source parse makeLexer get sameToken EOF st lex_arg parser_arg =
  let
    val input_text = text_of st
    val consumed = Unsynchronized.ref false
    fun input_string _ = if !consumed then "" else (consumed := true; input_text)
    val lexer = makeLexer input_string lex_arg
    val eof_pos = get_pos st (String.size input_text)
    val dummyEOF = EOF (eof_pos, eof_pos)
    fun invoke lexstream = parse (0, lexstream, print_error st, parser_arg)
    fun loop lexer =
      let
        val (res, lexer) = invoke lexer
        val (nextToken, lexer) = get lexer
      in if sameToken (nextToken, dummyEOF) then res else loop lexer end
  in loop lexer end

(* Header of the generated lexer in "[state]" mode: like "Isabelle_lex_yacc.header", but the
   helpers take the state object, and "arg", "init" and "base" are defined with defaults that a
   language overrides in its "lex_user_declarations" (they come first in the generated file's
   user part, later definitions shadow earlier ones; "eof" is polymorphic in the argument so that
   it stays valid after an override of "arg"):
     arg   - the lexer's (and parser's) argument type, by default the bare state;
     init  - creates the argument for a parse from the context and the source;
     base  - projects the argument to the bare state. *)
fun header () =
  "open Lex_yacc_state\n" ^
  "structure Tokens = Tokens\n" ^
  "type svalue = Tokens.svalue\n" ^
  "type ('a,'b) token = ('a,'b) Tokens.token\n" ^
  "type lexresult= (svalue,pos) token\n" ^
  "type arg = Lex_yacc_state.T\n" ^
  "fun base (st : arg) : Lex_yacc_state.T = st\n" ^
  "fun eof _ = Tokens.EOF(Position.none, Position.none)\n"

fun linker name =
  "structure "^name^" =\n"^
  "struct\n"^
  "  structure "^name^"LrVals =\n"^
  "    "^name^"LrValsFun(structure Token = LrParser.Token)\n"^
  "  structure "^name^"Lex =\n"^
  "    "^name^"LexFun(structure Tokens = "^name^"LrVals.Tokens)\n"^
  "  structure "^name^"Parser =\n"^
  "    JoinWithArg(\n"^
  "      structure LrParser = LrParser\n"^
  "      structure ParserData = "^name^"LrVals.ParserData\n"^
  "      structure Lex = "^name^"Lex\n"^
  "    )\n"^
  "  fun parse_source ctxt source =\n"^
  "    let\n"^
  "      val st = "^name^"Lex.UserDeclarations.init ctxt source\n"^
  "    in\n"^
  "      Lex_yacc_state.parse_source\n"^
  "        "^name^"Parser.parse\n"^
  "        "^name^"Parser.makeLexer\n"^
  "        "^name^"Parser.Stream.get\n"^
  "        "^name^"Parser.sameToken\n"^
  "        "^name^"LrVals.Tokens.EOF\n"^
  "        ("^name^"Lex.UserDeclarations.base st) st st\n"^
  "    end\n"^
  "end\n"

end
\<close>

SML_import \<open>structure Lex_yacc_state = struct open Lex_yacc_state end\<close>

subsection \<open>Generation\<close>

text \<open>
  \<^verbatim>\<open>MlLexYacc_State.generate\<close> is \<^verbatim>\<open>MlLexYacc.generate\<close> of the patched library, parameter
  \<^verbatim>\<open>state\<close> included; the command below always calls it with \<^verbatim>\<open>expert = false\<close> and
  \<^verbatim>\<open>state = true\<close>. It uses the library's generators \<^verbatim>\<open>MlLexExe\<close> and \<^verbatim>\<open>MlYaccExe\<close>, its highlighter
  \<^verbatim>\<open>MlLexYaccHighlighter\<close> and its \<^verbatim>\<open>Isabelle_lex_yacc\<close> (header, linker, reset).
\<close>

ML\<open>
structure MlLexYacc_State = struct

  fun generate verbose expert state no_reflect no_linking yacc_only lex_only name lex_decl lex_defs lex_rules yacc_decl yacc_defs yacc_rules thy = 
      let
        
        fun trace s = if verbose then writeln s else ()
        val _ = if state andalso expert
                then error "ml_lex_yacc: the options [state] and [expert] cannot be combined (an expert supplies their own lexer header and linking)"
                else ()
        val no_linking = if no_reflect orelse yacc_only orelse lex_only then true else no_linking 
        fun store show_msg ext data  =
          let
            val dir_name = "lex_yacc"
            fun path_of ext = (Path.make [dir_name, name^"."^ext])
            val _ = Export.export thy (Path.binding0 (path_of ext)) (Bytes.contents_blob (Bytes.string data))
          in
            if show_msg then writeln(Export.message thy (Path.make [dir_name])) else ()
          end
        val ctxt = Proof_Context.init_global thy

        val _ = Option.map ML_Lex.read_source lex_decl
        val _ = Option.map ML_Lex.read_source yacc_decl

        val _ = MlLexYaccHighlighter.scan_yacc_defs ctxt yacc_defs
        val _ = MlLexYaccHighlighter.scan_yacc_rules ctxt yacc_rules
        val _ = MlLexYaccHighlighter.scan_lex_defs ctxt lex_defs
        val _ = MlLexYaccHighlighter.scan_lex_rules ctxt lex_rules

        val lex_decl_syms = case lex_decl of NONE => [] | SOME l => Input.source_explode l
        val lex_syms = if expert
                       then (lex_decl_syms)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Input.source_explode lex_defs)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Input.source_explode lex_rules)
                       else (Symbol_Pos.explode((if state then Lex_yacc_state.header () else Isabelle_lex_yacc.header ())^"\n", Position.none))@
                            (lex_decl_syms)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Symbol_Pos.explode("%header (functor "^name^"LexFun(structure Tokens: "^name^"_TOKENS));\n", Position.none))@
                            (Symbol_Pos.explode(if state then "%arg (st : UserDeclarations.arg);\n" else "", Position.none))@
                            (Input.source_explode lex_defs)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Input.source_explode lex_rules)
        val lex_spec_string = Symbol_Pos.content lex_syms;
        val lex_pos_vec = Vector.fromList (map #2 lex_syms @ [Position.none]);
        fun lex_pos_map offset = Vector.sub (lex_pos_vec, Int.min (Int.max (0, offset), Vector.length lex_pos_vec - 1));
        val lex_sml = if yacc_only 
                      then let val _ = (trace "Skipping lex ...") in  "" end  
                      else let
                        val _ = trace "Running lex ... "
                        val _ = Isabelle_lex_yacc.reset()
                        val _ = if verbose then store true "lex" lex_spec_string else ()
                        val lex_sml = MlLexExe.run verbose (SOME lex_pos_map) lex_spec_string
                        val _ = Isabelle_lex_yacc.reset()  
                        val _ = trace "  Storing lex.sml ... "
                        val _ = if verbose then store false "lex.sml" lex_sml else ()
                      in
                        lex_sml 
                      end 


        val yacc_decl_syms = case yacc_decl of NONE => [] | SOME l => Input.source_explode l
        val yacc_syms = if expert
                       then (yacc_decl_syms)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Input.source_explode yacc_defs)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Input.source_explode yacc_rules)
                       else (yacc_decl_syms)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Symbol_Pos.explode("%name "^name^"\n", Position.none))@
                            (Symbol_Pos.explode("%pos Position.T\n", Position.none))@
                            (Symbol_Pos.explode(if state andalso not (String.isSubstring "%arg" (Input.string_of yacc_defs))
                                                then "%arg (st) : Lex_yacc_state.T\n" else "", Position.none))@
                            (Input.source_explode yacc_defs)@
                            (Symbol_Pos.explode("\n%%\n", Position.none))@
                            (Input.source_explode yacc_rules)
        val yacc_spec_string = Symbol_Pos.content yacc_syms;
        val yacc_pos_vec = Vector.fromList (map #2 yacc_syms @ [Position.none]);
        fun yacc_pos_map offset = Vector.sub (yacc_pos_vec, Int.min (Int.max (0, offset), Vector.length yacc_pos_vec - 1));

        val (yacc_sig, yacc_sml) = if lex_only 
                      then let val _ = (trace "Skipping yacc ...") in  ("", "") end  
                      else let
                        val _ = trace "Running yacc ... "
                        val _ = if verbose then store false "grm" yacc_spec_string else ()
                        val _ = Isabelle_lex_yacc.reset()
                  
                        val yacc_res = MlYaccExe.run verbose (SOME yacc_pos_map) yacc_spec_string
                        val _ = Isabelle_lex_yacc.reset()  
                        val yacc_sig = #sigs yacc_res
                        val yacc_sml = #ml yacc_res
                        val yacc_desc = #desc yacc_res
                        val _ = Isabelle_lex_yacc.reset()  
                        val _ = trace "  Storing grm.sml, grm.sig, and grm.desc ... "
                        val _ = if verbose then store false "grm.sml" yacc_sml else ()
                        val _ = if verbose then store false "grm.sig" yacc_sig else ()
                        val _ = if verbose then case yacc_desc of SOME data => store false "grm.desc" data | NONE => () else ()
                      in
                        (yacc_sig, yacc_sml)
                      end

        val thy' = if no_reflect  
                      then let val _ = (trace "Skipping reflection code into ML environment ...") in  thy end  
                      else let
                        val generated_code = yacc_sig^"\n\n"^lex_sml^"\n\n"^yacc_sml 
                
                        val _ = trace "Reflecting generated code ... "
                        val toks =
                          ML_Lex.read generated_code
                          |> map (fn Antiquote.Text tok => tok 
                                   | _ => error "Unexpected antiquote in generated code")
                        val flags: ML_Compiler.flags =
                           {environment = ML_Env.SML_export, redirect = false, verbose = false, catch_all = true,
                            debug = NONE, writeln = writeln, warning = warning}
                        val thy' = Context.theory_map (
                          ML_Context.exec (fn () => 
                            ML_Compiler.eval flags Position.none toks
                          )
                        ) thy
                      in
                        thy'
                      end
        val thy'' = if expert orelse no_linking 
                    then let val _ = trace "Skipping linking ... " in thy' end
                    else let 
                      val link_sml = if state then Lex_yacc_state.linker name else Isabelle_lex_yacc.linker name
                      val _ = if verbose then store false "link.sml" link_sml else ()
                      val _ = trace "Linking ... "
                      val toks =
                        ML_Lex.read link_sml
                        |> map (fn Antiquote.Text tok => tok 
                                 | _ => error "Unexpected antiquote in generated code")
                      val flags: ML_Compiler.flags =
                         {environment = ML_Env.Isabelle, redirect = false, verbose = false, catch_all = true,
                          debug = NONE, writeln = writeln, warning = warning}
                    in
                      Context.theory_map (
                        ML_Context.exec (fn () => 
                          ML_Compiler.eval flags Position.none toks
                        )
                      ) thy'
                    end
      in
        thy''
      end;

end
\<close>

subsection \<open>The Command\<close>

ML \<open>
local
  val parse_options =
    Scan.optional (\<^keyword>\<open>[\<close> |-- Parse.list Parse.name --| \<^keyword>\<open>]\<close>) []

  val parse_lex =
    Scan.optional (\<^keyword>\<open>lex_user_declarations\<close> |-- Parse.ML_source >> SOME) NONE --
    (\<^keyword>\<open>lex_definitions\<close> |-- Parse.input Parse.cartouche) --
    (\<^keyword>\<open>lex_rules\<close> |-- Parse.input Parse.cartouche)

  val parse_yacc =
    Scan.optional (\<^keyword>\<open>yacc_user_declarations\<close> |-- Parse.ML_source >> SOME) NONE --
    (\<^keyword>\<open>yacc_definitions\<close> |-- Parse.input Parse.cartouche) --
    (\<^keyword>\<open>yacc_rules\<close> |-- Parse.input Parse.cartouche)
in
  val _ = Outer_Syntax.command \<^command_keyword>\<open>ml_lex_yacc_state\<close>
          "Generate and load a re-entrant SML parser based on lex/yacc specifications."
        (
          (parse_options -- Parse.name --| \<^keyword>\<open>where\<close> --
           parse_lex --| \<^keyword>\<open>and\<close> --
           parse_yacc)
        >> (fn (((opts, name), ((lex_user, lex_defs), lex_rules)),
                ((yacc_user, yacc_defs), yacc_rules)) =>
            let
              val _ = if member (op =) opts "expert"
                      then error ("ml_lex_yacc_state: the option [expert] is not supported " ^
                                  "(an expert supplies their own lexer header and linking)")
                      else ()
              val is_verbose = member (op =) opts "verbose"
              val no_linking = member (op =) opts "no_linking"
              val no_reflect = member (op =) opts "no_reflect"
              val yacc_only = member (op =) opts "yacc_only"
              val lex_only = member (op =) opts "lex_only"
            in
              Toplevel.theory (fn thy =>
               Multithreading.synchronized "Lex/Yacc generation." global_lex_yacc_lock (fn () =>
                MlLexYacc_State.generate is_verbose false (* expert *) true (* state *)
                  no_reflect no_linking yacc_only lex_only name
                  lex_user lex_defs lex_rules
                  yacc_user yacc_defs yacc_rules thy))
            end)
        )
end
\<close>

end
