From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed TwoArgs Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Payload UCS4Widen
  UnicodeMaximum UnicodeAllocation UnicodeJoinFrame UnicodeJoinMeasure UnicodeJoinProbe
  UnicodeJoinAllocate UnicodeJoinCopy UnicodeResizeGuard UnicodeResizeMinimum.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (n old : nat).

  (* Keep the allocation failure independent of any character reads.
     For a larger copy only the old prefix is written. *)
  Definition ur_materialize u p n Φ :=
    (∃ P c failure success,
      uj_value P (call_ptr (uj_max u) p) u32 (class_limit c) ∗ P ∗
      uj_allocate (uj_new u) (Z.of_nat n) c failure success ∗
      ((P -∗ failure -∗ Φ (val_of_loc NULL_loc)) ∧
       (∀ r, ⌜r ≠ NULL_loc⌝ -∗ P -∗ success r -∗
         ∃ old R, reads_size R (call_ptr (uj_length u) p) (Z.of_nat old) ∗ R ∗
           (R -∗ uj_copy_at u r 0 p (Nat.min n old) (Φ (val_of_loc r))))))%I.

  Theorem wp_resize_copy api u p nv n Φ :
    val_to_Z nv i64 = Some (Z.of_nat n) ->
    fntbl_entry api (ur_copy_body u) -∗ ur_materialize u p n Φ -∗ WP call_index api p nv {{ Φ }}.
  Proof.
    iIntros (Hnv) "Hfn (%P & %c & %F & %K & #Hmax & HP & Halloc & Hnext)".
    iApply (wp_indexed_frame (ur_copy_body u) "unicode" "length"
      _ _ _ _ _ eq_refl eq_refl Hnv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|k [|out [|? ?]]]; try discriminate.
    rewrite /indexed_locals /=. iDestruct "Hlocals" as "(Hk & Hout & _)".
    iAssert (pointer_word a p) with "[$Ha]" as "Ha"; first done.
    iAssert (integer_field b i64 (Z.of_nat n)) with "[Hb]" as "Hb".
    { iSplit; first done. iExists nv. by iFrame. }
    iPoseProof (read_uj_value _ _ a with "Hmax") as "#Hlocal".
    indexed_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply ("Hlocal" with "[$Ha $HP]"). iIntros (w Hw) "[Ha HP]".
    iApply (wp_wand with "(Halloc [] [])"); [done|done|].
    iIntros (r) "Hspace". iApply (wps_unicode_space with "Hout Hspace"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Hout HF".
      iSpecialize ("Hfail" with "HP HF"). indexed_jump.
      iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_integer with "Hb") as "Hb".
      iApply wps_return. by iFrame.
    - iDestruct "Hnext" as "[_ Hsuccess]". iIntros (r' [Hr Hout]) "Hout HK".
      iDestruct ("Hsuccess" $! r' with "[] HP HK") as (old R) "(#Hlen & HR & Hcopy)"; first done.
      indexed_jump. indexed_jump. wps_bind.
      iApply (wp_ur_minimum with "Hlen Ha Hb HR"). iIntros (m Hm) "Ha Hb HR".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hm with "Hk"). iIntros "Hk".
      iPoseProof (read_cursor out r') as "#Hdest".
      iApply (wps_uj_copy _ _ _ _ _ _ 0 _ _ _ _ _ _ _ _ with
        "Hdest [] [$Hout] [] Ha Hk (Hcopy HR)"); [iApply read_uj_zero|done|done|].
      iIntros "Hout _ Ha Hk Hresult". wps_bind. iApply (read_cursor with "Hout"). iIntros "Hout".
      iDestruct (forget_word with "Hout") as "Hout". iDestruct (forget_word with "Ha") as "Ha".
      iDestruct (forget_integer with "Hk") as "Hk". iApply wps_return. by iFrame.
  Qed.
End Copy.
