(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory Bibtex2html
  imports BibTeX
  keywords "bibtex2html" :: thy_decl
begin

section\<open>bibtex2html: BibTeX Databases as Web Pages\<close>

text\<open>
  \<open>bibtex2html [title = "...", person = "..."] "path"\<close> writes the entries of \<open>benv\<close> - everything the \<open>bibtex\<close> and
  \<open>bibtex_load\<close> commands have read since the last \<open>reset_benv\<close> - as a web page in the style of the
  dblp computer science bibliography; with \<open>exports "Thy#0" ...\<close> only the entries of the given
  stored databases; \<open>person\<close> names the person whose publications these are, whose name is
  set darker, as on dblp's person pages. The path is relative to the theory's directory; written are
  \<^item> \<^verbatim>\<open>path.html\<close>, the list of the entries, grouped by year, newest first;
  \<^item> \<^verbatim>\<open>path.css\<close>, the style sheet (light and dark);
  \<^item> \<^verbatim>\<open>path_abstracts/key.html\<close>, for every entry with an \<^verbatim>\<open>abstract\<close> field: the entry, its abstract
    and its BibTeX source; the entry on the main page links to it;
  \<^item> \<^verbatim>\<open>path_bibtexs/key.bib\<close>, for every entry: its BibTeX source as a database of its own - the
    string definitions it uses, the entry and the entry its \<^verbatim>\<open>crossref\<close> names; the entry links
    to it.
  An entry links to what its fields name: \<^verbatim>\<open>doi\<close>, \<^verbatim>\<open>url\<close>, \<^verbatim>\<open>eprint\<close> (arXiv), \<^verbatim>\<open>pdf\<close>, \<^verbatim>\<open>ps\<close>,
  \<^verbatim>\<open>slides\<close> and \<^verbatim>\<open>file\<close> (in the format of JabRef and Mendeley); a relative path is relative to the
  page.

  The steps are ML functions of \<^verbatim>\<open>Bibtex2html\<close> (and \<^verbatim>\<open>Bibtex_Html\<close>, \<^verbatim>\<open>bibtex_html.ML\<close>), so that a
  filter on the AST can be put in between:
  @{verbatim [display] \<open>Bibtex2html.objects thy        (* the entry objects of benv *)
|> filter my_filter            (* Position.T BibTeX_Ast.object -> bool *)
|> Bibtex2html.generate thy {path = "out/pubs", title = "Publications", person = NONE}\<close>}
\<close>

ML_file\<open>bibtex_html.ML\<close>

ML\<open>
structure Bibtex2html = struct

(* What "resolve" needs from benv: the string definitions and the entries (for "crossref"). *)
fun resolver thy =
  let val benv = BEnv.get (Context.Theory thy)
  in
    {strings = fn name => Option.map #2 (Symtab.lookup (BEnv.strings_of benv) name),
     entry = BEnv.lookup_entry benv}
  end

(* The entry objects of benv, in the order they were read. *)
fun objects thy = BEnv.entries_of (BEnv.get (Context.Theory thy))

(* The entry objects of stored databases ("[stored as ...]" keys). *)
fun objects_of_units thy keys =
  keys |> maps (fn key =>
    (case BEnv.get_ast key thy of
       SOME (BibTeX_Ast.Bib objs) => objs
     | SOME (BibTeX_Ast.Object obj) => [obj]
     | SOME (BibTeX_Ast.Fld _) => []
     | NONE => error ("no stored bibtex database named " ^ quote key)))
  |> filter (fn BibTeX_Ast.Entry _ => true | _ => false)

fun resolve thy objs =
  let val r = resolver thy
  in map_filter I (map_index (fn (i, obj) => Bibtex_Html.resolve r i obj) objs) end

(* Writes the page, the style sheet, the abstract pages and the BibTeX sources; returns the
   paths written. *)
fun write thy {path, title, person} (entries : Bibtex_Html.entry list) =
  let
    val base = Path.append (Resources.master_directory thy) (Path.explode path)
    val dir = Path.dir base
    val name = Path.file_name base
    val abstracts = name ^ "_abstracts"
    val with_abstract = filter (fn e => is_some (Bibtex_Html.field e "abstract")) entries
    fun abstract_file key = abstracts ^ "/" ^ Bibtex_Html.safe_name key ^ ".html"
    fun abstract_href key =
      if exists (fn e => #key e = key) with_abstract then SOME (abstract_file key) else NONE
    val bibtexs = name ^ "_bibtexs"
    fun bibtex_file key = bibtexs ^ "/" ^ Bibtex_Html.safe_name key ^ ".bib"
    val numbers = Bibtex_Html.numbered entries
    val _ = Isabelle_System.make_directory dir
    val html_path = Path.append dir (Path.basic (name ^ ".html"))
    val css_path = Path.append dir (Path.basic (name ^ ".css"))
    val _ = File.write html_path
      (Bibtex_Html.page {title = title, css_href = name ^ ".css", abstract_href = abstract_href,
                         bibtex_href = SOME o bibtex_file, person = person} entries)
    val _ = File.write css_path Bibtex_Html.css
    val _ = if null with_abstract then ()
            else ignore (Isabelle_System.make_directory (Path.append dir (Path.basic abstracts)))
    val abstract_paths =
      with_abstract |> map (fn e =>
        let
          val number =
            the_default 0 (Option.map #2 (find_first (fn (e', _) => #key e' = #key e) numbers))
          val p = Path.append dir (Path.explode (abstract_file (#key e)))
          val _ = File.write p
            (Bibtex_Html.abstract_page
               {title = title, css_href = "../" ^ name ^ ".css",
                back_href = "../" ^ name ^ ".html#" ^ Bibtex_Html.safe_name (#key e),
                bibtex_href = SOME ("../" ^ bibtex_file (#key e)),
                number = number, person = person} e)
        in p end)
    val r = resolver thy
    val _ = if null entries then ()
            else ignore (Isabelle_System.make_directory (Path.append dir (Path.basic bibtexs)))
    val bibtex_paths =
      entries |> map (fn e =>
        let val p = Path.append dir (Path.explode (bibtex_file (#key e)))
        in File.write p (Bibtex_Html.snippet r e); p end)
  in html_path :: css_path :: abstract_paths @ bibtex_paths end

fun generate thy {path, title, person} objs =
  let
    val entries = resolve thy objs
    val written = write thy {path = path, title = title, person = person} entries
    val n_abstracts = length (filter (fn e => is_some (Bibtex_Html.field e "abstract")) entries)
    fun plural n s = Int.toString n ^ " " ^ s ^ (if n = 1 then "" else "s")
    val _ =
      writeln ("bibtex2html: " ^ Int.toString (length entries) ^ " entr" ^
               (if length entries = 1 then "y" else "ies") ^ " written to " ^
               Path.print (hd written) ^
               (if null entries then ""
                else " (and " ^ plural n_abstracts "abstract page" ^ ", " ^
                     plural (length entries) "BibTeX file" ^ ")"))
  in written end

val options =
  Scan.optional
    (Parse.$$$ "[" |-- Parse.list1 (Parse.name -- (Parse.$$$ "=" |-- Parse.!!! Parse.embedded))
      --| Parse.$$$ "]") []

val _ = Outer_Syntax.command \<^command_keyword>\<open>bibtex2html\<close>
  "Write the BibTeX entries of the environment (or of stored databases) as a web page"
  (options -- Parse.path -- Scan.optional (Parse.$$$ "exports" |-- Parse.!!! (Scan.repeat1 Parse.string)) []
   >> (fn ((opts, path), keys) => Toplevel.theory (fn thy =>
        let
          val _ = List.app (fn (n, _) => if member (op =) ["title", "person"] n then ()
                    else error ("bibtex2html: unknown option " ^ quote n ^
                                " (known: title, person)")) opts
          val title = the_default "Publications" (AList.lookup (op =) opts "title")
          val person = AList.lookup (op =) opts "person"
          val objs = if null keys then objects thy else objects_of_units thy keys
          val _ = generate thy {path = path, title = title, person = person} objs
        in thy end)))

end
\<close>

end
