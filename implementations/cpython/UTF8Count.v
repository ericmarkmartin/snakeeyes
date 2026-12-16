From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack StatefulDecode.

Local Open Scope Z_scope.

Definition full_count (saved : option val) (n : Z) :=
  match saved with None => None | Some _ => Some n end.

Section Count.
  Context `{!refinedcG Σ}.

  (* The caller may omit the count entirely, or supply writable storage
     whose previous bytes need not encode any integer. *)
  Lemma wps_count_guard Q Ψ slot out saved yes no join :
    has_layout_loc slot void* ->
    slot ↦ val_of_loc out -∗ count_slot out saved -∗
    (slot ↦ val_of_loc out -∗ count_slot out saved -∗
      match saved with
      | Some _ => WPs yes {{ Q, Ψ }}
      | None => WPs no {{ Q, Ψ }}
      end) -∗
    WPs (if{PtrOp, join}: (use{PtrOp} (Val slot)) then yes else no) {{ Q, Ψ }}.
  Proof.
    iIntros (Hslot) "Hslot Hout Hnext".
    wps_bind. iApply (wp_ptr_local _ _ _ Hslot with "Hslot"). iIntros "Hslot".
    destruct saved as [old|].
    - iDestruct "Hout" as "[%Hsafe Hout]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hout") as "#Halloc".
      iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "[]");
        first by iApply wp_if_precond_alloc.
      rewrite bool_decide_true; last by intros ->; destruct Hsafe as [H _].
      by iApply ("Hnext" with "Hslot [$Hout]").
    - iDestruct "Hout" as %->.
      iApply (wps_if_ptr _ _ _ _ _ _ _ (val_to_of_loc _) with "[]");
        first iApply wp_if_precond_null.
      rewrite bool_decide_false; last by intros H; apply H.
      by iApply ("Hnext" with "Hslot []").
  Qed.

  Lemma wps_count_write Q Ψ out old v n next :
    val_to_Z v i64 = Some n ->
    count_slot out (Some old) -∗
    (count_post out (Some old) (Some n) -∗ WPs next {{ Q, Ψ }}) -∗
    WPs (Val out <-{IntOp i64} Val v; next) {{ Q, Ψ }}.
  Proof.
    iIntros (Hv) "[%Hsafe Hout] Hnext".
    destruct Hsafe as (Hnz & Hl & Hlen). have Hvlen := val_to_Z_length _ _ _ Hv.
    iApply (wps_store _ _ _ (IntOp i64) with "[Hout]"); first done.
    - by iExists old; iFrame.
    - iIntros (_) "Hout". iApply "Hnext". iExists v. by iFrame.
  Qed.
End Count.
