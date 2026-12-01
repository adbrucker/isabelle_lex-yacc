(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory BibTeX_Cmd_Tests
  imports BibTeX_Tests
begin

section\<open>Command-level Tests\<close>

ML\<open>
fun count_entries thy = length (BEnv.entries_of (BEnv.get (Context.Theory thy)))
\<close>

subsection\<open>A database in the theory\<close>

text\<open>Keys and string definitions are reported as definitions; the macro \<open>jfm\<close> and the month
  \<open>mar\<close> are hyperlinked to their definitions, the \<^verbatim>\<open>crossref\<close> to the proceedings - which comes
  later, as BibTeX wants it.\<close>

bibtex\<open>
@string{jfm = {Journal of Formal Methods}}

@article{a:2024,
  author  = {Doe, Jane},
  title   = {A Title},
  journal = jfm,
  month   = mar,
  year    = 2024
}

%@highlight
@inproceedings{b:2025,
  author   = {Roe, Richard},
  title    = {Another Title},
  crossref = {p:2025},
  pages    = {1--10}
}

@proceedings{p:2025,
  title     = {Proceedings of the Workshop},
  publisher = {Example Press},
  year      = 2025
}
\<close>

ML\<open>
val _ = check "three entries" (count_entries \<^theory> = 3)
val _ = check "stored" (is_some (BEnv.get_ast "BibTeX_Cmd_Tests#0" \<^theory>))
(* the inproceedings inherits year and publisher, and the title of the proceedings as booktitle *)
val [_, b, _] = Bibtex2html.resolve \<^theory> (Bibtex2html.objects \<^theory>)
val _ = check "crossref inheritance"
          (Bibtex_Html.field b "year" = SOME "2025" andalso
           Bibtex_Html.field b "booktitle" = SOME "Proceedings of the Workshop" andalso
           Bibtex_Html.field b "crossref" = NONE)
\<close>

subsection\<open>Errors\<close>

ML\<open>
fun fails s = (ignore (run_source "bibtex" (Input.string s) \<^theory>); false) handle ERROR _ => true
val _ = check "repeated entry (case-insensitive)" (fails "@misc{x:1, note = {n}}\n@misc{X:1, note = {m}}")
val _ = check "repeated entry across databases" (fails "@misc{A:2024, note = {n}}")
val _ = check "syntax error" (fails "@misc{x:2, note = }")
val _ = check "unknown antiquotation" (fails "%@nonsense\n@misc{x:3, note = {n}}")
\<close>

subsection\<open>Antiquotations and navigation\<close>

text\<open>An antiquotation in a \<^verbatim>\<open>%\<close> comment attaches to the next object or field.
  \<^verbatim>\<open>[d]\<close> goes to the first field of an entry and \<^verbatim>\<open>[rrd]\<close> to the second (as in the other
  members, the first \<^verbatim>\<open>r\<close> sets the cursor to 1); \<^verbatim>\<open>[uu]\<close> goes from a field to its entry (a
  final \<^verbatim>\<open>u\<close> alone does not move).\<close>

bibtex\<open>
%@probe_ast[rrd]
@misc{c:2020,
  title = {T},
  % @term \<open>(2::nat) + 2 = 4\<close>
  note  = {N}
}
\<close>

ML\<open>
val _ = check "navigation to the second field"
          (case !BIB_AST of BibTeX_Ast.Fld f => BibTeX_Ast.field_name f = "note" | _ => false)
val _ = check "term" (!BIB_TERM_PROBE = \<^term>\<open>(2::nat) + 2 = 4\<close>)
\<close>

bibtex\<open>
@misc{d:2020,
  %@probe_ast[uu]
  title = {T}
}
\<close>

ML\<open>
val _ = check "up to the entry"
          (case !BIB_AST of BibTeX_Ast.Object (BibTeX_Ast.Entry {key, ...}) =>
             BibTeX_Ast.ident_name key = "d:2020" | _ => false)
\<close>

text\<open>An antiquotation with a level: the actions run in ascending order of levels.\<close>

bibtex\<open>
% @ML(2) \<open>val order = order @ [2]\<close>
@misc{e:2020, note = {n}}
% @ML(1) \<open>val order = [1]\<close>
@misc{f:2020, note = {n}}
\<close>

ML\<open>val _ = check "levels" (order = [1, 2])\<close>

subsection\<open>A database in a file, export and reset\<close>

bibtex_load "examples/sample.bib"

ML\<open>
val _ = check "sample" (count_entries \<^theory> = 7 + 6)
\<close>

bibtex_export "output/sample_export" exports "BibTeX_Cmd_Tests#4"

ML\<open>
val exported = File.read (Path.append (Resources.master_directory \<^theory>)
                            \<^path>\<open>output/sample_export.bib\<close>)
val _ = check "export" (String.isSubstring "@phdthesis{wolff:2023," exported)
\<close>

subsection\<open>The web page\<close>

bibtex2html [title = "Sample Publications", person = "Burkhart Wolff"] "output/sample"
  exports "BibTeX_Cmd_Tests#4"

ML\<open>
local
  val dir = Path.append (Resources.master_directory \<^theory>) \<^path>\<open>output\<close>
  val page = File.read (Path.append dir \<^path>\<open>sample.html\<close>)
  val abstract = File.read (Path.append dir \<^path>\<open>sample_abstracts/doe.ea_2025.html\<close>)
  fun has s = String.isSubstring s page
  val u = Bibtex_Html.utf8
in
  val _ = check "css" (File.exists (Path.append dir \<^path>\<open>sample.css\<close>))
  val _ = check "title" (has "<title>Sample Publications</title>")
  val _ = check "years, newest first"
            (case (first_field "<li class=\"year\">2025" page, first_field "<li class=\"year\">2022" page) of
               (SOME (a, _), SOME (b, _)) => size a < size b
             | _ => false)
  val _ = check "authors" (has ("Jean-Fran" ^ u 0xE7 ^ "ois M" ^ u 0xFC ^ "ller") andalso
                           has "Ludwig van der Berg" andalso has "et al.")
  val _ = check "crossref venue"
            (has "In: <span class=\"booktitle\">Formal Methods: 27th International Symposium, FM 2025")
  val _ = check "series from a macro" (has "Lecture Notes in Computer Science 15999")
  val _ = check "doi" (has "href=\"https://doi.org/10.1007/978-3-000-00000-0_7\"")
  val _ = check "file" (has "href=\"papers/doe-2025.pdf\">PDF</a>")
  val _ = check "arXiv" (has "href=\"https://arxiv.org/abs/2501.01234\"")
  val _ = check "abstract link" (has "href=\"sample_abstracts/doe.ea_2025.html\">Abstract</a>")
  val _ = check "no abstract link for others" (not (String.isSubstring "smith_2024.html" page))
  val _ = check "person" (has "<span class=\"person this-person\">Burkhart Wolff</span>" andalso
                          not (has "this-person\">Jane Doe"))
  val _ = check "numbers per kind" (has "[c1]" andalso has "[j1]" andalso has "[b1]" andalso has "[i2]")
  val _ = check "abstract page" (String.isSubstring "<em>document models</em>" abstract andalso
                                 String.isSubstring "href=\"../papers/doe-2025.pdf\"" abstract andalso
                                 String.isSubstring "@inproceedings{doe.ea:2025," abstract)
  val _ = check "BibTeX links"
            (has "href=\"sample_bibtexs/doe.ea_2025.bib\">BibTeX</a>" andalso
             has "href=\"sample_bibtexs/smith_2024.bib\">BibTeX</a>" andalso
             String.isSubstring "href=\"../sample_bibtexs/doe.ea_2025.bib\">BibTeX</a>" abstract)
  (* the BibTeX file of an entry is a database of its own: the strings it uses, the entry, its
     crossref *)
  val snippet = File.read (Path.append dir \<^path>\<open>sample_bibtexs/doe.ea_2025.bib\<close>)
  val _ = check "BibTeX file"
            (case parse snippet of
               [BibTeX_Ast.String {name = n1, ...}, BibTeX_Ast.String {name = n2, ...},
                BibTeX_Ast.Entry {key = k1, ...}, BibTeX_Ast.Entry {key = k2, ...}] =>
                 map BibTeX_Ast.ident_name [n1, n2, k1, k2] = ["lncs", "spring", "doe.ea:2025", "fm2025"]
             | _ => false)
end
\<close>

text\<open>\<open>reset_benv\<close> empties the environment again.\<close>

reset_benv

ML\<open>val _ = check "reset" (count_entries \<^theory> = 0)\<close>

subsection\<open>Warnings\<close>

text\<open>Warnings do not stop the reading. A paper filed as \<^verbatim>\<open>@proceedings\<close> (it has authors and
  a \<^verbatim>\<open>booktitle\<close>) gets a warning - expected here:\<close>

bibtex\<open>
@proceedings{w:2023,
  author    = {Doe, Jane},
  editor    = {Roe, Richard},
  title     = {A Paper},
  booktitle = {Proceedings of the Conference},
  year      = 2023
}
\<close>

ML\<open>val _ = check "a warning is no error" (count_entries \<^theory> = 1)\<close>

end
