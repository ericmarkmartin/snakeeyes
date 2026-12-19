From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextActions ContextCases ArgsFinalizer
  ArgumentSwap ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Ownership Collection.
From SnakeEyes.CAPI Require Import Unary HandleTable.
From SnakeEyes.CPython Require Import Increment GCReference GCLinks GCTrackFrame GCTrack
  ObjectDropType TuplePushFrame TupleFreeFrame TupleDropCache TupleDropDispatch
  ArgumentDropPlan ArgumentExactFields ArgumentDropQueue ArgumentPayload.
Require SnakeEyes.Examples.ArgumentSwap.Disposed.

Local Open Scope Z_scope.

Definition argument_length twice := Z.of_nat (length (items twice)).

Section Release.
  Context `{!refinedcG Σ}.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Variable e : tuple_drop.
  Variable push : tuple_push.
  Variable t interp : loc.
  Variable b : Z.

  Definition argument_tuple succ pred twice :=
    (releasing_tuple e push (ptr old) (ptr <$> items twice) ∗
     tuple_threads push t interp b ∗ tracer_disabled (td_runtime e) ∗
     low_count (push_base push) (max_int u32) ∗ insertion Pointer succ pred (ptr old))%I.

  Definition argument_recycled twice P :=
    (low_count (push_base push) (max_int u32) ∗
      cache_exit push t interp b (ptr old) (argument_length twice) P)%I.

  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.

  Theorem wp_argument_release api dealloc succ pred twice order P :
    push_base push = ptr 0%nat -> 50 < b ->
    tuple_release_entries e push api dealloc -∗
    payload_destructor γ η tab e push t interp b succ pred (argument_length twice) order P -∗
    Disposed.release γ η tab
      (argument_machine tab (argument_tuple succ pred twice) (argument_recycled twice P))
      (λ _,emp%I) api twice order.
  Proof.
    iIntros (Hbase Hb) "(#Hapi & #Hdec & #Hdealloc & #Htype & #Hentries)
      Hcallback (_ & Hold & _) Hw".
    iDestruct (expose_argument with "Hw") as "(Hw & Harg & Hstorage)".
    iAssert (argument_tuple succ pred twice) with "[Hstorage]" as "Hstorage"; first done.
    iDestruct "Hstorage" as "(Htuple & Hthreads & Htrace & Hcls & Hgc)".
    have Hlen : 1 ≤ argument_length twice ≤ 20 by destruct twice.
    set Q := λ k head, (retired γ old ∗ payload_finished γ η tab order ∗ P k head)%I.
    iPoseProof (wp_exact_tuple_release γ η argument_outside argument_fixed ptr e push api dealloc
      t interp b succ pred (installed twice) published (ledger order) None old
      (tuple (items twice)) (items twice) Q Hlen Hb (shape twice) eq_refl Hbase
      (last_argument twice order)
      with "[$Hapi $Hdec $Hdealloc $Htype $Hentries] Htuple Hthreads Htrace Hcls Hgc Hold Hw
        [Harg Hcallback]") as "Hrun".
    - iIntros "Hdead Hitems Hw Hthreads Htail Htrace Hslot".
      iApply (wp_argument_items γ η tab _ _ _ _ _ with "Hdec Hitems Hw").
      iIntros "Hdying".
      iPoseProof (wp_payload_call γ η tab dealloc e push t interp b succ pred _ _ _
        with "Hdealloc Htype Hcallback Hdying Harg [$Hthreads $Htail $Htrace $Hslot]") as "Hpayload".
      iApply (wp_wand with "Hpayload").
      iIntros (_) "[Hfinish (%k & %head & %Hk & Hthreads & Hbucket & HP)]".
      iExists k, head. rewrite /Q. by iFrame.
    - iApply (wp_wand with "Hrun").
      iIntros (_) "[Hcls (%k & %head & %Hk & Hthreads & Hbucket & Hcached & Hout)]".
      iDestruct "Hout" as "($ & ($ & Hw & Harg) & HP)".
      iApply expose_argument. iFrame "Hw Harg".
      iAssert (argument_recycled twice P) with "[Hcls Hthreads Hbucket Hcached HP]" as "Hstorage"; last done.
      iFrame "Hcls". iExists k, head. by iFrame.
  Qed.
End Release.
