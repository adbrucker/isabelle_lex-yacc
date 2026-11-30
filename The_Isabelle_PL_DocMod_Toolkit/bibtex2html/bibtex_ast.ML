(* Abstract syntax of BibTeX databases.

   The grammar is that of BibTeX 0.99 as described in Patashnik's "BibTeXing" and made precise in
   N. H. F. Beebe's grammar for "bibparse" (see BibTeX_Parser.thy): a database is a sequence of
   "@"-objects - entries "@type{key, field = value, ...}", string definitions "@string{name =
   value}", preambles "@preamble{value}" and comments "@comment{...}" - with arbitrary text between
   them, which BibTeX ignores. A value is a "#"-concatenation of pieces: a braced or quoted string,
   a number, or the name of a string definition (a macro).

   What is shared with the other front-ends is the position-annotation machinery ("'a nodeInfo",
   "'a comment", "navi", "'a ident"), identical in shape to its namesakes. The comments are the
   "%" line comments of the database (and the text between the objects); they are attached to the
   next object or field. *)

structure BibTeX_Ast = struct

datatype navi = up | Up | right | down

datatype 'a comment = Raw_txt of (string*'a) list
                    | Antiquotation
                        of {tag : string * 'a} * navi
                          list * {level : int} * {cartouche : string * 'a}

datatype 'a nodeInfo = OnlyPos of 'a | NodeInfo of 'a comment list * 'a

datatype 'a ident = Ident of string * int * 'a nodeInfo

(* A piece of a value, as written: the text of a braced or quoted string without its outer
   delimiters (inner braces are kept, they matter for the case of the letters and for the
   splitting of names), a number, or a macro. *)
datatype 'a piece = Braced of string * 'a nodeInfo
                  | Quoted of string * 'a nodeInfo
                  | Number of string * 'a nodeInfo
                  | Macro of 'a ident

type 'a value = 'a piece list   (* the pieces of "p1 # p2 # ..." *)

datatype 'a field = Field of 'a ident * 'a value * 'a nodeInfo

(* "delim" is true for an object written with parentheses, "@type(key, ...)", false for braces;
   it is kept so that the pretty printer writes the object back as it was written. *)
datatype 'a object =
    Entry of {kind : 'a ident, key : 'a ident, fields : 'a field list, parens : bool,
              info : 'a nodeInfo}
  | String of {name : 'a ident, value : 'a value, parens : bool, info : 'a nodeInfo}
  | Preamble of {value : 'a value, parens : bool, info : 'a nodeInfo}
  | Comment of string * 'a nodeInfo    (* "@comment" and the text that follows it, as written *)

datatype 'a root = Bib of 'a object list
                 | Object of 'a object
                 | Fld of 'a field

fun pos_of_NodeInfo (OnlyPos pos) = pos
  | pos_of_NodeInfo (NodeInfo (_, pos)) = pos

fun comments_of_NodeInfo (OnlyPos _) = []
  | comments_of_NodeInfo (NodeInfo (cs, _)) = cs

fun ident_name (Ident (s, _, _)) = s
fun nodeInfo_of_ident (Ident (_, _, ni)) = ni
fun pos_of_ident id = pos_of_NodeInfo (nodeInfo_of_ident id)

fun nodeInfo_of_piece (Braced (_, ni)) = ni
  | nodeInfo_of_piece (Quoted (_, ni)) = ni
  | nodeInfo_of_piece (Number (_, ni)) = ni
  | nodeInfo_of_piece (Macro id) = nodeInfo_of_ident id

fun nodeInfo_of_object (Entry {info, ...}) = info
  | nodeInfo_of_object (String {info, ...}) = info
  | nodeInfo_of_object (Preamble {info, ...}) = info
  | nodeInfo_of_object (Comment (_, info)) = info

fun pos_of_object obj = pos_of_NodeInfo (nodeInfo_of_object obj)

fun nodeInfo_of_field (Field (_, _, ni)) = ni
fun pos_of_field f = pos_of_NodeInfo (nodeInfo_of_field f)

(* Field names, entry types, keys and macro names are case-insensitive in BibTeX. *)
val canonical = String.map Char.toLower

fun field_name (Field (id, _, _)) = canonical (ident_name id)
fun field_value (Field (_, v, _)) = v

fun lookup_field fields name =
  (case List.find (fn f => field_name f = canonical name) fields of
     SOME f => SOME (field_value f)
   | NONE => NONE)

end
