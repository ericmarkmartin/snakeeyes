From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects BufferExports Result Codecs.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap
  ByteArrayHeap ByteArrayAcquire ByteArrayNewHeader ByteArrayNewReserve ByteArrayCopyLoan
  ByteArrayConcatChoices ByteArrayConcatModel ByteArrayConcatPrivate ByteArrayConcatPublish
  ByteArrayConcatApi ByteArrayHistoryModel ByteArrayHistoryFresh.
From SnakeEyes.Examples.StringMutation Require Import RewriteSlot HistoryEffect.

Local Open Scope Z_scope.

Section Result.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc),
    !ghost_mapG Σ nat (list byte)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.

  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).
  Local Notation source := (ac_source d γ κ ptr outside f).

  Definition ac_snapshot e u r proxy h x xs rows old errors v :=
    let original := old :: xs in
    (array_inventory u r ∗
      ((⌜val_to_loc v = Some NULL_loc⌝ ∗ recovery errors ∗
        (source e proxy h x xs rows old ∨ source e proxy h x xs rows rewritten)) ∨
       (∃ p, ⌜val_to_loc v = Some p ∧ p.2 ≠ 0 ∧ p.2 ≠ h.2 ∧
          ∀ y, live rows y -> p.2 ≠ (ptr y).2⌝ ∗
        heap errors None ∗ source e proxy h x xs rows rewritten ∗
        array_owned token u p ∗ copied_array token p (original ++ original))))%I.

  (* Discharge the private result map using the physical owner. The
     returned row contains the image before the reentrant write. *)
  Lemma ac_snapshot_result η e u r proxy h x xs rows old errors v :
    let machine := ac_machine env c pool t interp cls mt η (source e proxy h x xs rows) u r in
    object_post machine (ac_private token η u)
      (history_effect (ac_model interp xs) (ACInput false) (ACInput true)
        (ACWorld old ∅ ∅ errors)) v -∗
    ac_snapshot e u r proxy h x xs rows old errors v.
  Proof.
    intros machine. iIntros "(%out & %after & %Hout & Hpost)".
    destruct (ac_history_cases _ _ _ _ _ Hout) as [[-> ->]|[-> [-> | ->]]].
    - iDestruct "Hpost" as "[(%p & [%Hv %Hp] & Hnew) (Htarget & Hclass & Hheap & Hlog)]".
      iDestruct (ac_private_row with "Hlog Hnew") as (bs Hbs) "(_ & Howner & Hrow & _)".
      rewrite ac_history_payload in Hbs. injection Hbs as <-.
      iDestruct (ac_result_apart with "Htarget Howner") as %Hsep.
      iFrame "Hclass". iRight. iExists p. iSplit; first done. by iFrame.
    - iDestruct "Hpost" as "[%Hv (Htarget & Hclass & Hheap & _)]".
      iFrame "Hclass". iLeft. iSplit; first done. iSplitL "Hheap"; first done. by iLeft.
    - iDestruct "Hpost" as "[%Hv (Htarget & Hclass & Hheap & _)]".
      iFrame "Hclass". iLeft. iSplit; first done. iSplitL "Hheap"; first done. by iRight.
  Qed.
End Result.
