From SnakeEyes.Runtime Require Import Text StoredText.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeASCIIOrder.

(* The two wide layouts have the same comparison policy.
   Latin-1 uses one byte, but lacks the compact ASCII fast path. *)
Definition class_storage c :=
  match c with
  | CompactASCII => StoredASCII
  | CompactLatin => StoredOctets
  | CompactBMP | CompactWide => StoredWide
  end.

Lemma uca_stored_result c s bytes :
  uca_result (class_width c) s bytes = stored_ascii (class_storage c) s bytes.
Proof. destruct c; reflexivity. Qed.
