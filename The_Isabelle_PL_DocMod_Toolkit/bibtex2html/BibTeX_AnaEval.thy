(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory BibTeX_AnaEval
  imports BibTeX_Env
begin

section\<open>Analyse and Eval\<close>

text\<open>
  \<open>analyse_and_eval\<close> is the BibTeX counterpart of the passes of the same name of the other
  front-ends: a walk over a parsed \<open>root\<close>, threading \<open>benv\<close> through, collecting every
  antiquotation action paired with its \<open>level\<close> instead of applying it, and hyperlinking every use
  of a name to its definition. What is specific to BibTeX:

  \<^item> \<^bold>\<open>Definitions.\<close> A string definition \<^verbatim>\<open>@string{name = value}\<close> defines \<open>name\<close> from that point
    on (a later one overrides it, as in BibTeX); an entry defines its key. A key that is already
    defined is an error (BibTeX: ``Repeated entry''), compared without regard to case.
  \<^item> \<^bold>\<open>Uses.\<close> A macro in a value is hyperlinked to its string definition (the month abbreviations
    are predefined); an undefined one is a warning, as in BibTeX. The value of a \<^verbatim>\<open>crossref\<close>
    field is hyperlinked to the entry it names - which, as BibTeX requires, may come later in the
    database; an unknown one is a warning.
  \<^item> \<^bold>\<open>Checks.\<close> A field given twice is a warning (BibTeX ignores the second); a field the
    standard styles require for the type of the entry (\<^verbatim>\<open>journal\<close> for an \<^verbatim>\<open>@article\<close>, \<open>\<dots>\<close>)
    is a warning if it is missing - looking also at the entry of its \<^verbatim>\<open>crossref\<close>, from which it
    inherits. A \<^verbatim>\<open>@proceedings\<close> with an \<^verbatim>\<open>author\<close>, or with a \<^verbatim>\<open>booktitle\<close> that is not
    (a part of) its title, is a warning: it is most likely a paper in the volume, an
    \<^verbatim>\<open>@inproceedings\<close>.
  \<^item> \<^bold>\<open>Closest context and navigation\<close> as in the other front-ends, on a tree of three levels: the
    database (\<open>Bib\<close>), its objects (\<open>Object\<close>), the fields of an entry (\<open>Fld\<close>). A comment before
    an object is attached to it, a comment before a field to the field; \<^verbatim>\<open>u\<close> goes from a field
    to its entry, \<^verbatim>\<open>d\<close> from an entry to its first field, \<^verbatim>\<open>rrd\<close> to the second.
\<close>

ML\<open>
structure AnaEval = struct

structure A = BibTeX_Ast
open BEnv

type acts = (int * (Context.generic -> Context.generic)) list

fun pos_of_root (A.Bib _) = Position.none
  | pos_of_root (A.Object obj) = A.pos_of_object obj
  | pos_of_root (A.Fld f) = A.pos_of_field f

(* Exactly-once dispatch of every antiquotation, as in the other members. *)
structure Dispatched_Antiqs = struct
  val state : Position.T A.comment list Unsynchronized.ref Thread_Data.var = Thread_Data.var ()
  fun current () =
    (case Thread_Data.get state of
       SOME r => r
     | NONE => raise Fail "Dispatched_Antiqs: outside of analyse_and_eval")
  fun with_fresh f = Thread_Data.setmp state (SOME (Unsynchronized.ref [])) f ()
  fun already_dispatched c = member (op =) (!(current ())) c
  fun mark c = let val r = current () in r := c :: !r end
end

(* Navigation: the same four-letter language and rules as in C11 (see MicroRust_AnaEval.thy for
   the rules, which are repeated here for a tree of three kinds of nodes). *)
fun category (A.Fld _) = 0
  | category (A.Object _) = 1
  | category (A.Bib _) = 2

fun run_length [] = 0
  | run_length (ctx as top :: _) =
      let
        val cat = category top
        fun count (x :: xs) = if category x = cat then 1 + count xs else 0
          | count [] = 0
      in count ctx end

fun select_u ([], ctx) = ([], ctx)
  | select_u (A.up :: rest_navi, ctx) =
      if null rest_navi then ([], ctx)
      else (case ctx of
              [_] => select_u (rest_navi, ctx)
            | _ :: rest_ctx => select_u (rest_navi, rest_ctx)
            | [] => ([], ctx))
  | select_u (A.Up :: rest_navi, ctx) =
      let val n = run_length ctx in
        if n > 1 then select_u (rest_navi, List.drop (ctx, n - 1))
        else (case ctx of
                [_] => select_u (A.up :: rest_navi, ctx)
              | _ :: rest_ctx => select_u (A.up :: rest_navi, rest_ctx)
              | [] => ([], ctx))
      end
  | select_u (navi, ctx) = (navi, ctx)

fun children_of _ (A.Bib objs) = map A.Object objs
  | children_of _ (A.Object (A.Entry {fields, ...})) = map A.Fld fields
  | children_of _ (A.Object _) = []
  | children_of antiq_pos (A.Fld _) =
      error ("select_ast: a field is a leaf, no \"r\"/\"d\" children" ^ Position.here antiq_pos)

fun select_rd (_, [], node) = node
  | select_rd (antiq_pos, navi as A.down :: _, node) = select_count_r (antiq_pos, 1, navi, node)
  | select_rd (antiq_pos, A.right :: rest, node) = select_count_r (antiq_pos, 1, rest, node)
  | select_rd (antiq_pos, A.up :: _, _) =
      error ("select_ast: \"u\" after \"r\"/\"d\"" ^ Position.here antiq_pos)
  | select_rd (antiq_pos, A.Up :: _, _) =
      error ("select_ast: \"U\" after \"r\"/\"d\"" ^ Position.here antiq_pos)
and select_count_r (antiq_pos, n, A.right :: rest, node) =
      select_count_r (antiq_pos, n + 1, rest, node)
  | select_count_r (antiq_pos, n, A.down :: rest, node) =
      let val cs = children_of antiq_pos node in
        if n > length cs then
          error ("select_ast: navigation index " ^ Int.toString n ^ " out of range (only " ^
                 Int.toString (length cs) ^ " navigable children here)" ^ Position.here antiq_pos)
        else select_rd (antiq_pos, rest, nth cs (n - 1))
      end
  | select_count_r (antiq_pos, _, A.up :: _, _) =
      error ("select_ast: \"u\" after \"r\"" ^ Position.here antiq_pos)
  | select_count_r (antiq_pos, _, A.Up :: _, _) =
      error ("select_ast: \"U\" after \"r\"" ^ Position.here antiq_pos)
  | select_count_r (antiq_pos, _, [], _) =
      error ("select_ast: navigation string ends with a dangling \"r\", expected a final \"d\"" ^
             Position.here antiq_pos)

fun select_ast antiq_pos navi ctx =
  let val (rd, ctx') = select_u (navi, ctx)
  in select_rd (antiq_pos, rd, hd ctx') end

fun check_antiq benv (ctx : pos A.root list) (ni : pos A.nodeInfo) : acts =
  (case ni of
    A.OnlyPos _ => []
  | A.NodeInfo (cs, _) =>
      map_filter
        (fn c as A.Antiquotation ({tag = (tag, tag_pos)}, navi, {level},
                                  {cartouche = (body, body_pos)}) =>
              if Dispatched_Antiqs.already_dispatched c then NONE
              else
                let val mk {bib_antiq, ...} = benv in
                  (case Symtab.lookup bib_antiq tag of
                     NONE =>
                       error ("analyse_and_eval: no antiquotation handler registered for tag " ^
                              quote tag ^ Position.here tag_pos)
                   | SOME antiq_fun =>
                       (Dispatched_Antiqs.mark c;
                        SOME (level,
                              antiq_fun (benv, select_ast tag_pos navi ctx, level)
                                (body, body_pos))))
                end
          | A.Raw_txt _ => NONE)
        cs)

(* Reports. A name carries the range of its token; the definition of a predefined macro has no
   position. *)
fun report_decl kind name pos = Position.report pos (Position.entity_markup kind (name, pos))

fun report_use kind name use_pos def_pos =
  Position.report use_pos (Position.entity_markup kind (name, def_pos))

fun warn pos msg = (Position.report pos Markup.warning; warning (msg ^ Position.here pos))

(* The fields the standard styles (plain.bst) require, per type of entry; a list of
   alternatives stands for "one of them". Types not listed are not checked. *)
val required =
  [("article", [["author"], ["title"], ["journal"], ["year"]]),
   ("book", [["author", "editor"], ["title"], ["publisher"], ["year"]]),
   ("booklet", [["title"]]),
   ("conference", [["author"], ["title"], ["booktitle"], ["year"]]),
   ("inbook", [["author", "editor"], ["title"], ["chapter", "pages"], ["publisher"], ["year"]]),
   ("incollection", [["author"], ["title"], ["booktitle"], ["publisher"], ["year"]]),
   ("inproceedings", [["author"], ["title"], ["booktitle"], ["year"]]),
   ("manual", [["title"]]),
   ("mastersthesis", [["author"], ["title"], ["school"], ["year"]]),
   ("phdthesis", [["author"], ["title"], ["school"], ["year"]]),
   ("proceedings", [["title"], ["year"]]),
   ("techreport", [["author"], ["title"], ["institution"], ["year"]]),
   ("unpublished", [["author"], ["title"], ["note"]])]

(* The text of a value, macros left as their names: enough to read a key in "crossref". *)
fun plain_text v =
  String.concat (map (fn A.Braced (s, _) => s | A.Quoted (s, _) => s | A.Number (s, _) => s
                       | A.Macro id => A.ident_name id) v)

fun uses_in_value (mk {strings, ...}) (v : pos A.value) =
  List.app
    (fn A.Macro id =>
          let val name = A.ident_name id; val pos = A.pos_of_ident id in
            (case Symtab.lookup strings (A.canonical name) of
               SOME (def_pos, value) =>
                 if def_pos = Position.none
                 then Position.report_text pos Markup.typing
                        ("predefined BibTeX string " ^ quote (plain_text value))
                 else report_use "BibTeX string" name pos def_pos
             | NONE => warn pos ("BibTeX string " ^ quote name ^ " is undefined"))
          end
      | _ => ())
    v

fun define_string benv (name_id, value) =
  let
    val mk {strings, entries, order, preambles, bib_antiq, units} = benv
    val pos = A.pos_of_ident name_id
    val _ = report_decl "BibTeX string" (A.ident_name name_id) pos
  in
    mk {strings = Symtab.update (A.canonical (A.ident_name name_id), (pos, value)) strings,
        entries = entries, order = order, preambles = preambles, bib_antiq = bib_antiq,
        units = units}
  end

fun add_preamble (mk {strings, entries, order, preambles, bib_antiq, units}) v =
  mk {strings = strings, entries = entries, order = order, preambles = preambles @ [v],
      bib_antiq = bib_antiq, units = units}

fun define_entry benv (obj as A.Entry {key, ...}) =
      let
        val mk {strings, entries, order, preambles, bib_antiq, units} = benv
        val name = A.ident_name key
        val k = A.canonical name
        val pos = A.pos_of_ident key
        val _ =
          (case Symtab.lookup entries k of
             SOME (old, _) =>
               error ("Repeated entry " ^ quote name ^ " (first defined" ^ Position.here old ^
                      ")" ^ Position.here pos)
           | NONE => ())
        val _ = report_decl "BibTeX entry" name pos
      in
        mk {strings = strings, entries = Symtab.update (k, (pos, obj)) entries,
            order = k :: order, preambles = preambles, bib_antiq = bib_antiq, units = units}
      end
  | define_entry benv _ = benv

(* "keys" are the entries of the database being analysed (a crossref may point forward). *)
fun check_entry benv keys (A.Entry {kind, key, fields, ...}) =
      let
        val type_name = A.canonical (A.ident_name kind)
        (* fields given twice *)
        val _ =
          fold (fn f => fn seen =>
                  let val n = A.field_name f in
                    if member (op =) seen n
                    then (warn (A.pos_of_field f)
                            ("Field " ^ quote n ^ " is given twice in entry " ^
                             quote (A.ident_name key) ^ ", BibTeX ignores the second");
                          seen)
                    else n :: seen
                  end) fields [] |> ignore
        (* crossref *)
        val target =
          (case A.lookup_field fields "crossref" of
             NONE => NONE
           | SOME v =>
               let
                 val name = plain_text v
                 val pos = (case v of p :: _ => A.pos_of_NodeInfo (A.nodeInfo_of_piece p)
                                    | [] => A.pos_of_ident key)
                 val found =
                   (case AList.lookup (op =) keys (A.canonical name) of
                      SOME x => SOME x
                    | NONE =>
                        Option.map (fn obj => (A.pos_of_object obj, obj))
                          (BEnv.lookup_entry benv name))
               in
                 (case found of
                    SOME (def_pos, obj) => (report_use "BibTeX entry" name pos def_pos; SOME obj)
                  | NONE => (warn pos ("crossref: no entry " ^ quote name); NONE))
               end)
        val inherited =
          (case target of
             SOME (A.Entry {fields = tfields, kind = tkind, ...}) =>
               map A.field_name tfields @
               (if A.canonical (A.ident_name tkind) = "proceedings"
                   andalso is_some (A.lookup_field tfields "title")
                then ["booktitle"] else [])
           | _ => [])
        val present = map A.field_name fields @ inherited
        val _ =
          (case AList.lookup (op =) required type_name of
             NONE => ()
           | SOME reqs =>
               List.app (fn alts =>
                 if exists (member (op =) present) alts then ()
                 else warn (A.pos_of_ident key)
                        ("Entry " ^ quote (A.ident_name key) ^ " of type " ^ quote type_name ^
                         " has no " ^ space_implode " or " (map quote alts) ^ " field"))
                 reqs)
        (* A volume has editors and a title. An "author", or a "booktitle" that is not (a part
           of) the title - dblp gives volumes their acronym as booktitle - point to a paper in
           it. The texts are compared on their letters and digits, without regard to case. *)
        val _ =
          if type_name <> "proceedings" then ()
          else
            let
              fun letters v =
                String.translate (fn c => if Char.isAlphaNum c then String.str (Char.toLower c)
                                          else "") (plain_text v)
              val title = the_default "" (Option.map letters (A.lookup_field fields "title"))
              val by_author = is_some (A.lookup_field fields "author")
              val by_booktitle =
                (case A.lookup_field fields "booktitle" of
                   SOME v => not (String.isSubstring (letters v) title)
                 | NONE => false)
              val ns = (if by_author then ["\"author\""] else []) @
                       (if by_booktitle then ["a \"booktitle\" other than its title"] else [])
            in
              if null ns then ()
              else warn (A.pos_of_ident key)
                     ("Entry " ^ quote (A.ident_name key) ^ " of type \"proceedings\" has " ^
                      space_implode " and " ns ^ " - a paper in proceedings is an \"inproceedings\"")
            end
      in () end
  | check_entry _ _ _ = ()

fun walk_field benv ctx (f as A.Field (_, v, ni)) : acts =
  let
    val acts = check_antiq benv (A.Fld f :: ctx) ni
    val _ = uses_in_value benv v
  in acts end

fun walk_object keys ctx obj (benv, acc) =
  let
    val ctx' = A.Object obj :: ctx
    val here = check_antiq benv ctx' (A.nodeInfo_of_object obj)
  in
    (case obj of
       A.Entry {fields, ...} =>
         let
           val field_acts = maps (walk_field benv ctx') fields
           val benv' = define_entry benv obj
           val _ = check_entry benv' keys obj
         in (benv', acc @ here @ field_acts) end
     | A.String {name, value, ...} =>
         (uses_in_value benv value; (define_string benv (name, value), acc @ here))
     | A.Preamble {value, ...} =>
         (uses_in_value benv value; (add_preamble benv value, acc @ here))
     | A.Comment _ => (benv, acc @ here))
  end

fun keys_of objs =
  map_filter (fn obj as A.Entry {key, ...} =>
                  SOME (A.canonical (A.ident_name key), (A.pos_of_ident key, obj))
               | _ => NONE) objs

fun analyse_and_eval0 (root : pos A.root) thy =
  let
    val benv0 = get (Context.Theory thy)
    val ctx0 = [root]
  in
    (case root of
       A.Bib objs =>
         let val (benv1, acts) = fold (walk_object (keys_of objs) ctx0) objs (benv0, [])
         in (Context.theory_map (put benv1) thy, acts) end
     | A.Object obj =>
         let val (benv1, acts) = walk_object (keys_of [obj]) [] obj (benv0, [])
         in (Context.theory_map (put benv1) thy, acts) end
     | A.Fld f => (thy, walk_field benv0 ctx0 f))
  end

fun analyse_and_eval root thy = Dispatched_Antiqs.with_fresh (fn () => analyse_and_eval0 root thy)

end
\<close>

subsection\<open>Some Basic Antiquotation Settings\<close>

text\<open>
  The same demonstration antiquotations as in the other members (\<open>C11_AnaEval.thy\<close>, whose notes
  apply unchanged): \<open>probe_benv\<close>, \<open>probe_ast\<close>, \<open>highlight\<close>, \<open>term\<close>, \<open>ML\<close>, \<open>text\<close>,
  \<open>definition\<close> and \<open>lemma\<close>. They are written in a \<^verbatim>\<open>%\<close> comment, as \<^verbatim>\<open>% @term \<open>x + 1\<close>\<close>,
  and attach to the object or field that follows.
\<close>

declare [[ML_catch_all = true]]

ML\<open>
val BENV = Unsynchronized.ref BEnv.empty_benv;
val probe_benv =
  let fun probe (benv, _, _) (_ : string * Position.T) thy = (BENV := benv; thy)
  in BEnv.store_antiq ("probe_benv", BEnv.lift_theory_antiq probe) end

val BIB_AST = Unsynchronized.ref (BibTeX_Ast.Bib [] : Position.T BibTeX_Ast.root)
val probe_ast =
  let
    fun probe (_, ast, l) (_ : string * Position.T) thy =
      (writeln ("Level: " ^ Int.toString l);
       writeln ("Read : " ^ BibTeX_Pp.pp_root ast);
       BIB_AST := ast; thy)
  in BEnv.store_antiq ("probe_ast", BEnv.lift_theory_antiq probe) end

val highlight =
  let
    fun probe (_, ast, _) (_ : string * Position.T) thy =
      (Position.report (AnaEval.pos_of_root ast) Markup.intensify; thy)
  in BEnv.store_antiq ("highlight", BEnv.lift_theory_antiq probe) end

fun body_source (body, body_pos) =
  let
    val start_pos = Position.no_range_position body_pos
    val end_pos = Position.symbol_explode body start_pos
  in Input.source true body (start_pos, end_pos) end

val BIB_TERM_PROBE = Unsynchronized.ref (Free ("dummy_term_probe", dummyT) : term)
val term_antiq =
  let
    fun probe (_, ast, _) (body, body_pos) thy =
      let
        val ctxt = Proof_Context.init_global thy
        val encoded = Syntax.implode_input (body_source (body, body_pos))
        val t = Syntax.read_term ctxt encoded
          handle exn =>
            if Exn.is_interrupt exn then Exn.reraise exn
            else error ("term antiquotation: " ^ Runtime.exn_message exn ^
                        Position.here (AnaEval.pos_of_root ast))
      in (BIB_TERM_PROBE := t; thy) end
  in BEnv.store_antiq ("term", BEnv.lift_theory_antiq probe) end

val ml_antiq =
  let
    fun probe (_, _, _) (body, body_pos) : Context.generic -> Context.generic =
      ML_Context.exec (fn () =>
        ML_Context.eval_source (ML_Compiler.verbose true ML_Compiler.flags)
          (body_source (body, body_pos)))
      #> Local_Theory.propagate_ml_env
  in BEnv.store_antiq ("ML", probe) end

val BIB_TEXT_PROBE = Unsynchronized.ref ([] : Latex.text)
val text_antiq =
  let
    fun probe (_, _, _) (body, body_pos) thy =
      let
        val ctxt = Proof_Context.init_global thy
        val source = body_source (body, body_pos)
        val _ = Context_Position.reports ctxt (Document_Output.document_reports source)
        val latex = Document_Output.output_document ctxt {markdown = true} source
      in (BIB_TEXT_PROBE := latex; thy) end
  in BEnv.store_antiq ("text", BEnv.lift_theory_antiq probe) end

val definition_antiq =
  let
    fun probe (_, ast, _) (body, body_pos) thy =
      let
        val ctxt = Proof_Context.init_global thy
        val source = body_source (body, body_pos)
        val keywords = Keyword.no_major_keywords (Thy_Header.get_keywords' ctxt)
        val parser =
          Scan.option Parse_Spec.constdecl -- (Parse_Spec.opt_thm_name ":" -- Parse.prop) --
            Parse_Spec.if_assumes -- Parse.for_fixes
        val (((decl, spec), prems), params) =
          Parse.read_embedded ctxt keywords parser source
          handle exn =>
            if Exn.is_interrupt exn then Exn.reraise exn
            else error ("definition antiquotation: " ^ Runtime.exn_message exn ^
                        Position.here (AnaEval.pos_of_root ast))
        val lthy' =
          #2 (Specification.definition_cmd {verbose = false} decl params prems spec
                (Named_Target.theory_init thy))
      in Local_Theory.exit_global lthy' end
  in BEnv.store_antiq ("definition", BEnv.lift_theory_antiq probe) end

val lemma_antiq =
  let
    val short_statement =
      Parse_Spec.statement -- Parse_Spec.if_statement -- Parse.for_fixes
        >> (fn ((shows, assumes), fixes) =>
          (Binding.empty_atts, [Element.Fixes fixes, Element.Assumes assumes],
           Element.Shows shows))
    val parser =
      short_statement -- (Parse.$$$ "by" |-- Method.parse -- Scan.option Method.parse)
    fun probe (_, ast, _) (body, body_pos) thy =
      let
        val ctxt = Proof_Context.init_global thy
        val source = body_source (body, body_pos)
        val keywords = Keyword.no_major_keywords (Thy_Header.get_keywords' ctxt)
        fun fail exn =
          if Exn.is_interrupt exn then Exn.reraise exn
          else error ("lemma antiquotation: " ^ Runtime.exn_message exn ^
                      Position.here (AnaEval.pos_of_root ast))
        val ((binding, elems, concl), (m1, m2)) =
          Parse.read_embedded ctxt keywords parser source handle exn => fail exn
        val lthy' =
          (Specification.theorem_cmd {verbose = false, long = false, kind = Thm.theoremK}
             NONE (K I) binding [] elems concl (Named_Target.theory_init thy)
           |> tap (fn _ => (Method.report m1; Option.map Method.report m2 |> ignore))
           |> Proof.global_terminal_proof (m1, m2))
          handle exn => fail exn
      in Local_Theory.exit_global lthy' end
  in BEnv.store_antiq ("lemma", BEnv.lift_theory_antiq probe) end
\<close>

setup\<open>probe_benv\<close>
setup\<open>probe_ast\<close>
setup\<open>highlight\<close>
setup\<open>term_antiq\<close>
setup\<open>text_antiq\<close>
setup\<open>ml_antiq\<close>
setup\<open>definition_antiq\<close>
setup\<open>lemma_antiq\<close>

end
