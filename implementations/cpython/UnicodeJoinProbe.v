From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells Payload UCS4Widen
  UnicodeState UnicodeFlags UnicodeClass UnicodeMaximum UnicodeData CharKind.
Require SnakeEyes.CPython.UnicodeWriteCode SnakeEyes.CPython.UnicodeCharCode.
Require SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Probe.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ) (Φ : val -> iProp Σ).

  (* The same storage may supply both operands. Observations only
     borrow a readable portion and always return it before the next. *)
  Definition uj_value P e it n :=
    (□ ∀ Φ, P -∗ (∀ v, ⌜val_to_Z v it = Some n⌝ -∗ P -∗ Φ v) -∗ WP e {{ Φ }})%I.

  Lemma uj_access P R e it n :
    (□ (P -∗ R ∗ (R -∗ P))) -∗ uj_value R e it n -∗ uj_value P e it n.
  Proof.
    iIntros "#Hopen #Hread !>" (Φ) "HP Hnext".
    iDestruct ("Hopen" with "HP") as "[HR Hback]".
    iApply ("Hread" with "HR"). iIntros (v Hv) "HR".
    iApply ("Hnext" with "[] [HR Hback]"); first done. by iApply "Hback".
  Qed.

  Lemma read_uj_value api p a it n P :
    uj_value P (call_ptr api p) it n -∗
    uj_value (pointer_word a p ∗ P) (size_call_expr api a) it n.
  Proof.
    iIntros "#Hread !>" (Φ) "[Ha HP] Hnext".
    iPoseProof (read_cursor a p) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    rewrite /size_call_expr. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Hread" with "HP"). iIntros (v Hv) "HP".
    by iApply ("Hnext" with "[] [$Ha $HP]").
  Qed.

  Lemma wps_uj_save a k api p it n P s Q Φ :
    uj_value P (call_ptr api p) it n -∗
    pointer_word a p -∗ P -∗ k ↦|it_layout it| -∗
    (pointer_word a p -∗ P -∗ integer_field k it n -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val k <-{IntOp it} size_call_expr api a; s) {{ Q, Φ }}.
  Proof.
    iIntros "Hread Ha HP Hk Hnext". wps_bind.
    iPoseProof (read_uj_value _ _ a with "Hread") as "#Hget".
    iApply ("Hget" with "[$Ha $HP]"). iIntros (v Hv) "[Ha HP]".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hk"). by iApply ("Hnext" with "Ha HP").
  Qed.

  Lemma uj_maximum_from api ascii kind p bits c (P : iProp Σ) :
    flag_bit bits 6 = bool_to_Z (class_ascii c) -> kind_bits bits = class_kind c ->
    state_access p bits P -∗
    fntbl_entry api (UnicodeWriteCode.impl_PyUnicode_MAX_CHAR_VALUE ascii kind) -∗
    fntbl_entry ascii UnicodeDataCode.impl_snakeeyes_unicode_ascii -∗
    fntbl_entry kind UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    uj_value P (call_ptr api p) u32 (class_limit c).
  Proof.
    iIntros (Ha Hk). iIntros "#Hloan #Hfn #Hascii #Hkind !>" (Φ) "Hstate Hnext".
    iPoseProof (wp_PyUnicode_MAX_CHAR_VALUE_from _ _ _ _ _ _ _ Ha Hk
      with "Hloan Hfn Hascii Hkind Hstate") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hstate]". by iApply ("Hnext" with "[] Hstate").
  Qed.

  Lemma uj_maximum api ascii kind p bits c :
    flag_bit bits 6 = bool_to_Z (class_ascii c) -> kind_bits bits = class_kind c ->
    fntbl_entry api (UnicodeWriteCode.impl_PyUnicode_MAX_CHAR_VALUE ascii kind) -∗
    fntbl_entry ascii UnicodeDataCode.impl_snakeeyes_unicode_ascii -∗
    fntbl_entry kind UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    uj_value (state_byte p bits) (call_ptr api p) u32 (class_limit c).
  Proof.
    iIntros (Ha Hk) "Hfn Hascii Hkind".
    iApply (uj_maximum_from _ _ _ _ _ _ _ Ha Hk
      with "[] Hfn Hascii Hkind"). iApply state_access_byte.
  Qed.

  Lemma uj_width_from api p bits c (P : iProp Σ) :
    kind_bits bits = class_kind c ->
    state_access p bits P -∗
    fntbl_entry api UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    uj_value P (call_ptr api p) i32 (class_kind c).
  Proof.
    iIntros (Hk). iIntros "#Hloan #Hfn !>" (Φ) "Hstate Hnext".
    iPoseProof (wp_kind_state_from with "Hloan Hfn Hstate") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hstate]". rewrite Hk in Hv.
    by iApply ("Hnext" with "[] Hstate").
  Qed.

  Lemma uj_width api p bits c :
    kind_bits bits = class_kind c ->
    fntbl_entry api UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    uj_value (state_byte p bits) (call_ptr api p) i32 (class_kind c).
  Proof.
    iIntros (Hkind) "Hfn". iApply (uj_width_from _ _ _ _ _ Hkind with "[] Hfn").
    iApply state_access_byte.
  Qed.

  Lemma uj_data_from api e p n path (P : iProp Σ) :
    state_access p n P -∗
    data_entries api e path -∗
    reads_ptr (P ∗ data_fields p n path) (call_ptr api p) (data_pointer p path).
  Proof.
    iIntros "#Hloan #Hfn !>" (Φ) "[Hstate Hfields] Hnext".
    iPoseProof (wp_PyUnicode_DATA_from with "Hloan Hfn Hstate Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hstate & Hfields)".
    by iApply ("Hnext" with "[$Hstate $Hfields]").
  Qed.

  Lemma uj_data api e p n path :
    data_entries api e path -∗
    reads_ptr (state_byte p n ∗ data_fields p n path) (call_ptr api p) (data_pointer p path).
  Proof.
    iIntros "Hentries". iApply (uj_data_from with "[] Hentries"). iApply state_access_byte.
  Qed.
End Probe.
