(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * This session is part of the Isabelle PL DocMod Toolkit: BibTeX databases as document models in
 * Isabelle/PIDE, and their conversion to HTML (bibtex2html). The generation has been done with
 * Claude Sonnet 5.5; experience reports and comments are welcome.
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

theory BibTeX
  imports "BibTeX_Parser" "BibTeX_AnaEval" "PL_DocMod_Base.Doc_Listing"
  keywords "bibtex" :: thy_decl
  and      "bibtex_load" :: thy_load
  and      "bibtex_reject" :: diag
  and      "set_benv_default" "reset_benv" :: thy_decl
  and      "setup_backend" :: thy_decl
  and      "bibtex_export" :: thy_decl
  and      "exports" "verbatim"
begin

text\<open>
  The BibTeX member of the family: BibTeX databases as document models. The commands are
  \<open>bibtex \<open>...\<close>\<close> (a database written in the theory), \<open>bibtex_load "f.bib"\<close> (a database in a
  file), \<open>bibtex_reject\<close> (for negative tests), \<open>bibtex_export\<close> (writes stored databases back as a
  \<^verbatim>\<open>.bib\<close> file), \<open>reset_benv\<close>, \<open>set_benv_default\<close> and \<open>setup_backend\<close>, as in the other members;
  the conversion to HTML is \<^verbatim>\<open>Bibtex2html.thy\<close>. The concepts are those of the family:

  \<^item> \<^bold>\<open>Comments and antiquotations\<close> in \<^verbatim>\<open>%\<close> comments, attached to the next object or field
    (see \<^verbatim>\<open>BibTeX_Parser.thy\<close>; useless for BibTeX itself, but there for the asking).
  \<^item> \<^bold>\<open>Binding\<close>: keys and string definitions are reported with entity markup, uses of macros and
    the targets of \<^verbatim>\<open>crossref\<close> are hyperlinked to them, and the usual mistakes are warnings (see
    \<^verbatim>\<open>BibTeX_AnaEval.thy\<close>).
  \<^item> \<^bold>\<open>Navigation\<close>, \<^bold>\<open>levels\<close> and the \<^bold>\<open>semantic-backend hook\<close> exactly as in the other members.
\<close>

subsection\<open>Defining the Isar-toplevel Commands\<close>

ML\<open>
local open BEnv in

fun string_of_root (BibTeX_Ast.Bib objs) =
      let
        fun count p = length (filter p objs)
        val entries = count (fn BibTeX_Ast.Entry _ => true | _ => false)
        val strings = count (fn BibTeX_Ast.String _ => true | _ => false)
      in
        "Bib (" ^ Int.toString entries ^ " entr" ^ (if entries = 1 then "y" else "ies") ^
        (if strings > 0 then ", " ^ Int.toString strings ^ " string(s)" else "") ^ ")"
      end
  | string_of_root (BibTeX_Ast.Object obj) = "Object " ^ Position.here (BibTeX_Ast.pos_of_object obj)
  | string_of_root (BibTeX_Ast.Fld f) = "Field " ^ BibTeX_Ast.field_name f

(* The antiquotation actions are folded in ascending "level" order, then the root is stored, then
   the backend runs - as in the other members. *)
fun full_eval_and_store root text thy =
  let
    val (thy', antiq_evals) = AnaEval.analyse_and_eval root thy
    val sorted_evals = sort (fn ((l1, _), (l2, _)) => int_ord (l1, l2)) antiq_evals
    val context_for_store = fold (fn (_, f) => f) sorted_evals (Context.Theory thy')
    val (key, thy'') = store_root root text (Context.theory_of context_for_store)
    val _ = writeln (string_of_root root ^ "  [stored as " ^ key ^ "]")
  in get_backend thy'' root thy'' end

fun run_source cmd source thy =
  let val ctxt = Proof_Context.init_global thy in
    (case BibTeX_Parse.parse_loud BibTeX_Parse.Entry_Bib ctxt source of
       NONE => error (cmd ^ ": no result")
     | SOME root => full_eval_and_store root (Input.text_of source) thy)
  end

val _ = Outer_Syntax.command \<^command_keyword>\<open>bibtex\<close>
  "Read a BibTeX database, check it and add its entries to the environment"
  (Parse.input Parse.cartouche >> (fn source => Toplevel.theory (run_source "bibtex" source)))

(* "thy_load", for the file dependency (see "c11_file" in C11.thy). *)
val _ = Outer_Syntax.command \<^command_keyword>\<open>bibtex_load\<close>
  "Read a BibTeX database from a file, check it and add its entries to the environment"
  (Resources.parse_file >> (fn get_file =>
     Toplevel.theory (fn thy =>
       run_source "bibtex_load" (Token.file_source (get_file thy)) thy)))

fun report_benv_size label thy =
  let val mk {entries, strings, ...} = get (Context.Theory thy)
      fun count t = Int.toString (Symtab.fold (K (fn n => n + 1)) t 0)
  in writeln (label ^ ": " ^ count entries ^ " entr(y/ies), " ^ count strings ^ " string(s)") end

val _ = Outer_Syntax.command \<^command_keyword>\<open>set_benv_default\<close>
  "Nominate the current benv as the snapshot a later reset_benv restores"
  (Scan.succeed (Toplevel.theory (fn thy =>
     let val thy' = set_benv_default thy in report_benv_size "set_benv_default" thy'; thy' end)))

val _ = Outer_Syntax.command \<^command_keyword>\<open>reset_benv\<close>
  "Reset benv to the snapshot set_benv_default last nominated (or the empty benv)"
  (Scan.succeed (Toplevel.theory (fn thy =>
     let val thy' = reset_benv thy |> Doc_Listing.new_epoch
     in report_benv_size "reset_benv" thy'; thy' end)))

fun setup_backend source =
  ML_Context.expression (Input.pos_of source)
    (ML_Lex.read "Theory.setup (BEnv.set_backend (" @ ML_Lex.read_source source @
     ML_Lex.read "))")
  |> Context.theory_map

val _ = Outer_Syntax.command \<^command_keyword>\<open>setup_backend\<close>
  "Install the semantic backend run at the end of every bibtex/bibtex_load"
  (Parse.ML_source >> (Toplevel.theory o setup_backend))

(* "bibtex_export name exports key ..." writes the stored databases, printed back with
   "BibTeX_Pp.pp_root" (or, with "[verbatim]", as written), to "name.bib" in the theory's master
   directory - the same contract as the export commands of the other members. *)
fun run_export (verbatim, path, keys) thy =
  let
    val out_path = Path.append (Resources.master_directory thy) (Path.explode (path ^ ".bib"))
    fun unknown key =
      error ("no stored bibtex database named " ^ quote key ^
             " (expected one of the \"[stored as ...]\" keys the bibtex commands report)")
    fun text_of key =
      if verbatim then (case get_source key thy of SOME text => text | NONE => unknown key)
      else (case get_ast key thy of SOME root => BibTeX_Pp.pp_root root | NONE => unknown key)
    val _ = Isabelle_System.make_directory (Path.dir out_path)
    val _ = File.write out_path (space_implode "\n\n" (map text_of keys) ^ "\n")
    val _ = writeln ("Exported " ^ Int.toString (length keys) ^ " database(s) to " ^
                     Path.print out_path)
  in thy end

val export_args =
  Scan.optional (Parse.$$$ "[" |-- Parse.$$$ "verbatim" --| Parse.$$$ "]" >> K true) false --
    Parse.path -- (Parse.$$$ "exports" |-- Parse.!!! (Scan.repeat1 Parse.string))
  >> (fn ((verbatim, path), keys) => (verbatim, path, keys))

val _ = Outer_Syntax.command \<^command_keyword>\<open>bibtex_export\<close>
  "Export the given stored BibTeX database(s) into a .bib file"
  (export_args >> (fn args => Toplevel.theory (run_export args)))

fun run_reject source thy =
  let
    val ctxt = Proof_Context.init_global thy
    val rejected =
      (case BibTeX_Parse.parse_quiet BibTeX_Parse.Entry_Bib ctxt source of
         SOME _ => false
       | NONE => true)
      handle BibTeX_Parse.Rejected _ => true
    val _ =
      if rejected then writeln "OK: malformed input was correctly rejected as a BibTeX database."
      else error "Malformed-input test FAILED: the parser unexpectedly accepted this database."
  in thy end

val _ = Outer_Syntax.command \<^command_keyword>\<open>bibtex_reject\<close>
  "Check that a fragment is correctly rejected as a BibTeX database"
  (Parse.input Parse.cartouche >> (fn source => Toplevel.theory (run_reject source)))

end (* local open *)
\<close>

subsection\<open>The Document Antiquotation \<open>@{bibtex [options] "<text>"}\<close>\<close>

text\<open>
  The antiquotation sets a fragment of BibTeX in a document with the layout of a program listing
  (see \<^verbatim>\<open>Base/Doc_Listing.thy\<close> for the options and the layout). What belongs to BibTeX: the
  keywords are the types of the standard styles and the commands \<^verbatim>\<open>@string\<close>, \<^verbatim>\<open>@preamble\<close>,
  \<^verbatim>\<open>@comment\<close> (a word starts with \<^verbatim>\<open>@\<close>), comments start with \<^verbatim>\<open>%\<close>, strings are quoted; with
  \<open>checking_level\<close> 1 the text is read as a database, with 2 it is also analysed against \<open>benv\<close>
  (the result is dropped).
\<close>
ML\<open>
structure BibTeX_Listing =
struct

val keywords =
  map (fn s => "@" ^ s)
    ["article", "book", "booklet", "conference", "inbook", "incollection", "inproceedings",
     "manual", "mastersthesis", "misc", "online", "phdthesis", "proceedings", "techreport",
     "unpublished", "string", "preamble", "comment"]

val lang : Doc_Listing.lang =
  {keyword = fn w => member (op =) keywords (BibTeX_Ast.canonical w),
   (* a word that starts a word must also continue it: the scanner takes the longest run *)
   word_start = fn s => s = "@" orelse Doc_Listing.is_word_start s,
   word_char = fn s => s = "@" orelse Doc_Listing.is_word_char s,
   line_comments = ["%"], line_start_comments = [],
   block_comments = [], nested = false,
   quotes = [{quote = "\"", escape = "", multiline = true}]}

fun check {context} ctxt source =
  let
    val root =
      (case BibTeX_Parse.parse_loud BibTeX_Parse.Entry_Bib ctxt source of
         SOME root => root
       | NONE => error "bibtex: no result")
    val _ =
      if context
      then ignore (AnaEval.analyse_and_eval root (Proof_Context.theory_of ctxt))
      else ()
  in BibTeX_Pp.pp_root root end

end
\<close>

setup\<open>
  Doc_Listing.setup {name = "bibtex", lang = BibTeX_Listing.lang, check = BibTeX_Listing.check}
\<close>

text\<open>The environment as it stands now - the standard antiquotation handlers registered, the month
  abbreviations predefined, no entries - is what \<open>reset_benv\<close> restores.\<close>
set_benv_default

end
