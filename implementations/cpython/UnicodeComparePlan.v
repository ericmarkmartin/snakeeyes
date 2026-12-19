From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeUnit NamedLocals UnicodeCompareCode.

Local Open Scope string_scope.
Local Open Scope list_scope.

Record uo_symbols := UOSymbols {
  uo_kind : loc; uo_length : loc; uo_data : loc;
  uo_bytes : loc; uo_wide : loc; uo_unreachable : loc
}.

Definition uo_body e :=
  impl_unicode_compare (uo_data e) (uo_length e) (uo_unreachable e)
    (uo_bytes e) (uo_kind e) (uo_wide e).

(* The pinned target uses memcmp and four-byte wmemcmp in two
   cases. Seven further width pairs use inline cursor loops. *)
Inductive uo_loop := UO12 | UO14 | UO21 | UO22 | UO24 | UO41 | UO42.
Inductive uo_case := UOBytes | UOWide | UOLoop (k : uo_loop).

Definition uo_select x y :=
  match x, y with
  | ByteWidth, ByteWidth => UOBytes
  | ByteWidth, ShortWidth => UOLoop UO12
  | ByteWidth, LongWidth => UOLoop UO14
  | ShortWidth, ByteWidth => UOLoop UO21
  | ShortWidth, ShortWidth => UOLoop UO22
  | ShortWidth, LongWidth => UOLoop UO24
  | LongWidth, ByteWidth => UOLoop UO41
  | LongWidth, ShortWidth => UOLoop UO42
  | LongWidth, LongWidth => UOWide
  end.

Definition uo_left k :=
  match k with UO12 | UO14 => ByteWidth | UO21 | UO22 | UO24 => ShortWidth
  | UO41 | UO42 => LongWidth end.
Definition uo_right k :=
  match k with UO21 | UO41 => ByteWidth | UO12 | UO22 | UO42 => ShortWidth
  | UO14 | UO24 => LongWidth end.

Definition uo_tag k :=
  match k with UO12 => "12" | UO14 => "14" | UO21 => "21" | UO22 => "22"
  | UO24 => "24" | UO41 => "41" | UO42 => "42" end.

Definition uo_case_slots branch : list local_slot :=
  match branch with
  | UOBytes => [("cmp", it_layout i32)]
  | UOWide => [("cmp_wide", it_layout i32)]
  | UOLoop k =>
      [(("p1_" ++ uo_tag k)%string, void*); (("p2_" ++ uo_tag k)%string, void*);
       (("end_" ++ uo_tag k)%string, void*); (("c1_" ++ uo_tag k)%string, it_layout u32);
       (("c2_" ++ uo_tag k)%string, it_layout u32)]
  end.

Definition uo_common_slots : list local_slot :=
  [("kind1", it_layout i32); ("kind2", it_layout i32);
   ("data1", void*); ("data2", void*);
   ("len1", it_layout i64); ("len2", it_layout i64); ("len", it_layout i64)].

Definition uo_cases := [UOBytes; UOWide; UOLoop UO12; UOLoop UO14;
  UOLoop UO21; UOLoop UO22; UOLoop UO24; UOLoop UO41; UOLoop UO42].

Definition uo_layout := uo_common_slots ++ flat_map uo_case_slots uo_cases.

Lemma uo_unique e : NoDup (f_local_vars (uo_body e)).*1.
Proof. by apply (bool_decide_unpack _); vm_compute. Qed.

Lemma uo_order e : f_local_vars (uo_body e) ≡ₚ uo_layout.
Proof. by apply (bool_decide_unpack _); vm_compute. Qed.
