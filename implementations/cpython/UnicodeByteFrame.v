From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells UCS4Start ASCIIPrefix UnicodeMaximum
  UnicodeUnitsCode UnicodeByteGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record ub_frame := UBFrame {
  ub_start : loc; ub_end : loc; ub_word : loc; ub_value : loc;
  ub_cursor : loc; ub_saved : loc
}.

Definition ub_blocks f :=
  indexed_blocks impl_ucs1lib_find_max_char "begin" "end" (ub_start f) (ub_end f)
    [ub_word f; ub_value f; ub_cursor f; ub_saved f].

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (bs : list byte).

  Definition ub_temps f :=
    (ub_word f ↦|void*| ∗ ub_value f ↦|it_layout u64| ∗ ub_saved f ↦|void*|)%I.

  Definition ub_result R bs v :=
    (⌜val_to_Z v u32 = Some (class_limit (ub_class bs))⌝ ∗ R)%I.

  Definition ub_post f R bs v :=
    (ub_cursor f ↦|void*| ∗ ub_end f ↦|void*| ∗ ub_temps f ∗ ub_result R bs v)%I.

  Lemma wp_ub_frame api p R bs :
    fntbl_entry api impl_ucs1lib_find_max_char -∗
    (∀ f, ⌜has_layout_loc (ub_cursor f) void*⌝ -∗ ⌜has_layout_loc (ub_end f) void*⌝ -∗
      ub_cursor f ↦ val_of_loc p -∗ ub_end f ↦ val_of_loc (p +ₗ scan_size bs) -∗
      ub_temps f -∗ WPs Goto "#1" {{ ub_blocks f, ub_post f R bs }}) -∗
    WP call_pair api p (p +ₗ scan_size bs) {{ ub_result R bs }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame impl_ucs1lib_find_max_char "begin" "end" with "Hfn"); [done|done|].
    iIntros (a z locals Ha Hz) "Ha Hz Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|w [|v [|i [|s [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hw & Hv & Hi & Hs & _)".
    indexed_jump. iApply (wps_ucs_mirror with "[$Ha] Hi"); first done.
    iIntros "Ha [%Hi Hi]". iDestruct (forget_word with "Ha") as "Ha".
    iPoseProof ("Hbody" $! (UBFrame a z w v i s) with "[] [] Hi Hz [$Hw $Hv $Hs]") as "Hrun";
      [done|done|].
    iApply (wps_wand with "Hrun"). iIntros (r) "(Hi & Hz & (Hw & Hv & Hs) & Hresult)".
    rewrite /pair_post /indexed_locals /=. by iFrame.
  Qed.

  Lemma wps_ub_limit f R bs k :
    k = class_limit (ub_class bs) ->
    ub_cursor f ↦|void*| -∗ ub_end f ↦|void*| -∗ ub_temps f -∗ R -∗
    WPs Return (UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v k i32))
      {{ ub_blocks f, ub_post f R bs }}.
  Proof.
    iIntros (->) "Hi Hz Htemps HR". wps_bind.
    iApply (wp_cast_int _ _ (i2v (class_limit (ub_class bs)) u32) (class_limit (ub_class bs)));
      [by destruct (ub_class bs)|by destruct (ub_class bs)|].
    iNext. iApply wps_return. iFrame. by destruct (ub_class bs).
  Qed.
End Frame.
