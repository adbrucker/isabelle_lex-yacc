(******************************************************************************
 * Copyright (c) University of Paris-Saclay
 *
 * All rights reserved.
 *
 * Authors: Burkhart Wolff, Claude Sonnet 5.5
 *
 * SPDX-License-Identifier: BSD-2-Clause
 ******************************************************************************)

theory BibTeX_Ast
  imports Main
begin

text\<open>
  Just the BibTeX abstract syntax tree (structure \<^verbatim>\<open>BibTeX_Ast\<close>, in \<^verbatim>\<open>bibtex_ast.ML\<close>) and
  its pretty printer (\<^verbatim>\<open>bibtex_pp.ML\<close>), with none of the lex/yacc grammar that builds it - for
  the same reason as for the other front-ends: anything that only needs the \<^emph>\<open>types\<close>, such as
  a filter on the entries, does not have to pull in the \<^verbatim>\<open>ml_lex_yacc\<close> machinery.
\<close>

ML_file\<open>bibtex_ast.ML\<close>
ML_file\<open>bibtex_pp.ML\<close>

end
