From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary Branch IntBranch StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell MemCompare CStringLength
  UnicodeUnit UnicodeClass UnicodeData UnicodeJoinSource UnicodeJoinText UnicodeSourceAccess
  UnicodeSliceLoan UnicodeCompareInit UnicodeASCIIFrame UnicodeASCIIOrder
  UnicodeASCIIByte UnicodeASCIILeft UnicodeASCIIWide.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeReadCode
  SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uca_byte x := bool_decide (class_kind (ui_class x) = 1).

Lemma uca_is_byte x : uca_byte x = true -> class_width (ui_class x) = ByteWidth.
Proof. rewrite /uca_byte /class_kind. by destruct (class_width (ui_class x)). Qed.

Lemma uca_is_wide x s t :
  uca_byte x = false ->
  uca_result (class_width (ui_class x)) s t = compare_wide_ascii s t.
Proof. rewrite /uca_byte /class_kind. by destruct (class_width (ui_class x)). Qed.

Section Implementation.
  Context `{!refinedcG Σ}.

  Definition uca_entries e links x :=
    (fntbl_entry (uca_length e) ContainerCode.impl_PyUnicode_GET_LENGTH ∗
     fntbl_entry (uca_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
     data_entries (uca_data e) links (ui_path x))%I.

  Definition uca_services e x :=
    (if uca_byte x then strlen_bytes (uca_strlen e) ∗ mem_compare (uca_memcmp e)
      else fntbl_entry (uca_read e) UnicodeReadCode.impl_PyUnicode_READ)%I.

  Definition uca_last p x := (if uca_byte x then emp else uca_end p x)%I.

  (* This statement follows the object's physical width, accepting
     non-minimal storage. The bytes must be those of an ASCII C string. *)
  Theorem wp_PyUnicode_CompareWithASCIIString api e links p x s (q : loc) β bs :
    uj_text x s -> ul_aligned (ui_payload p x) (ui_class x) ->
    q.2 ≠ 0 -> byte0 ∉ bs -> Forall (λ b, byte_val b < 128) bs ->
    fntbl_entry api (uca_body e) -∗ uca_entries e links x -∗ uca_services e x -∗
    uj_source p x -∗ uca_last p x -∗ q ↦{β} terminated bs -∗
    WP call_pair api p q {{ v,
      ⌜val_to_Z v i32 = Some (uca_result (class_width (ui_class x)) s (byte_val <$> bs))⌝ ∗
      uj_source p x ∗ uca_last p x ∗ q ↦{β} terminated bs }}.
  Proof.
    iIntros (Hx Hlayout Hq Hclean Hascii) "Hapi (#Hlength & #Hkindfn & Hdata) Hlib Hs Hend Hstr".
    iPoseProof (unicode_access_source _ _ _ p x with "Hkindfn Hdata") as "[#Hk #Hd]".
    iPoseProof (uj_source_length _ p x with "Hlength") as "#Hn".
    have Hcount : ui_length x = character_count s by rewrite /ui_length (proj1 Hx).
    iEval (rewrite Hcount) in "Hn".
    iApply (wp_uca_frame with "Hapi"). iIntros (a b f) "Ha Hb (Hkind & Hbyte & Hwide)".
    uca_go. iApply (wps_uo_kind with "Hk Ha Hkind Hs"). iIntros "Ha Hkind Hs".
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hkind").
    iIntros (v Hv) "Hkind". iApply (wp_int_eq _ _ _ _ 1 _ Hv); first done. iNext.
    rewrite /uca_last /uca_services. fold (uca_byte x).
    have Hresult := uca_result_int (class_width (ui_class x)) s (byte_val <$> bs).
    destruct (uca_byte x) eqn:Hbyte.
    - have Hwidth := uca_is_byte _ Hbyte. rewrite Hwidth in Hresult.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hlib" as "[Hstrlen Hcmp]".
      iApply (wps_uca_byte _ _ _ _ _ _ _ _ _ _ _ Hwidth Hx Hq Hclean
        with "Hd Hn Hstrlen Hcmp Ha Hb Hbyte Hs Hstr").
      iIntros "Ha Hb Hbyte Hs Hstr". rewrite Hwidth /uca_post /uca_stack.
      iFrame "Hbyte Hwide Hs Hstr". iSplitL "Ha"; first by iApply forget_word.
      iSplitL "Hb"; first by iApply forget_word. iSplitL "Hkind"; first by iApply forget_integer.
      done.
    - have Heq : uca_result (class_width (ui_class x)) s (byte_val <$> bs) =
        compare_wide_ascii s (byte_val <$> bs) by apply uca_is_wide.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_uca_wide _ _ _ _ _ _ _ _ _ _ _ Hx Hlayout Hclean
        with "Hd Hn Hlib Ha Hb Hkind Hwide Hs Hend Hstr").
      iIntros "Ha Hb Hkind Hwide Hs Hend Hstr".
      rewrite -Heq /uca_post /uca_stack.
      iFrame "Hkind Hbyte Hwide Hs Hend Hstr".
      iSplitL "Ha"; first by iApply forget_word. iSplitL "Hb"; first by iApply forget_word. done.
  Qed.
End Implementation.
