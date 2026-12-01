(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory Wolff
  imports Bibtex2html
begin

section\<open>A Real-World Database: Burkhart Wolff's Publications\<close>

text\<open>The database is read and checked: the warnings (missing fields, fields given twice,
  undefined macros, ...) appear at their positions in \<^file>\<open>wolff.bib\<close>. The page goes to
  \<^verbatim>\<open>output/wolff.html\<close> (git-ignored), its abstracts to \<^verbatim>\<open>output/wolff_abstracts\<close>.\<close>

bibtex_load "wolff.bib"

bibtex2html [title = "Publications", person = "Burkhart Wolff"] "../output/wolff"

end
