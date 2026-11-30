(* Printing BibTeX ASTs back as BibTeX text, in a canonical layout: one field per line, indented
   by two blanks, field names aligned. Comments ("%" lines and the text between objects) are not
   printed - as in the other front-ends, the pretty printer prints the tree, not the source. *)

structure BibTeX_Pp = struct

open BibTeX_Ast

fun pp_piece (Braced (s, _)) = "{" ^ s ^ "}"
  | pp_piece (Quoted (s, _)) = "\"" ^ s ^ "\""
  | pp_piece (Number (s, _)) = s
  | pp_piece (Macro id) = ident_name id

fun pp_value v = space_implode " # " (map pp_piece v)

fun delims parens = if parens then ("(", ")") else ("{", "}")

fun pp_fields fields =
  let
    val width = fold (fn Field (id, _, _) => fn w => Int.max (w, size (ident_name id))) fields 0
    fun pad s = s ^ replicate_string (width - size s) " "
    fun pp_field (Field (id, v, _)) = "  " ^ pad (ident_name id) ^ " = " ^ pp_value v
  in space_implode ",\n" (map pp_field fields) end

fun pp_object (Entry {kind, key, fields, parens, ...}) =
      let val (l, r) = delims parens in
        "@" ^ ident_name kind ^ l ^ ident_name key ^
        (if null fields then "" else ",\n" ^ pp_fields fields ^ "\n") ^ r
      end
  | pp_object (String {name, value, parens, ...}) =
      let val (l, r) = delims parens
      in "@string" ^ l ^ ident_name name ^ " = " ^ pp_value value ^ r end
  | pp_object (Preamble {value, parens, ...}) =
      let val (l, r) = delims parens
      in "@preamble" ^ l ^ pp_value value ^ r end
  | pp_object (Comment (text, _)) = "@comment" ^ text

fun pp_field (f as Field _) = String.extract (pp_fields [f], 2, NONE)

fun pp_root (Bib objs) = space_implode "\n\n" (map pp_object objs)
  | pp_root (Object obj) = pp_object obj
  | pp_root (Fld f) = pp_field f

end
