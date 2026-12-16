From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binding Exception.
From SnakeEyes.CPython Require Import ExceptionCode Thread Raised GCTrackFrame NoMemoryGuard
  ReserveFields ReserveState ReservePool ReserveHeap.

Section Take.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable r : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c r t interp cls mt).

  Definition take_entries api : iProp Σ :=
    (∃ helper get, fntbl_entry api (impl_PyErr_GetRaisedException helper get) ∗
      fntbl_entry helper impl__PyErr_GetRaisedException ∗
      fntbl_entry get (impl__PyThreadState_GET (thread_tls c)))%I.

  Definition saved_error pool u :=
    let p := selected_error interp pool in
    (⌜u = val_of_loc p ∧ p.2 ≠ 0⌝ ∗ active_error r interp cls p)%I.

  Lemma reserve_take api :
    take_entries api -∗ get_raised_spec heap (error_owner r interp cls) api.
  Proof.
    iDestruct 1 as (helper get) "(Hapi & Hhelper & Hget)".
    iPoseProof (reserve_thread_access env c r t interp cls mt) as "#Htls".
    iPoseProof (wp__PyThreadState_GET with "Hget Htls") as "#Hthread".
    iApply (wp_PyErr_GetRaisedException with "Hapi Hhelper Hthread []"). iApply reserve_pending.
  Qed.

  (* Taking the pending error gives the caller the actual reserve
     instance, or the last-resort singleton. Its reference stays outside
     the heap used for the next attempt. *)
  Lemma wp_take_recovered api pool :
    take_entries api -∗ recovered env c r t interp cls mt pool -∗
    WP Call (Val api) [] {{ u, saved_error pool u ∗ heap (consume_reserve pool) None }}.
  Proof.
    iIntros "Hentries Hheap".
    iPoseProof (reserve_take with "Hentries") as "#Hget".
    iApply (wp_wand with "(Hget Hheap)"). iIntros (u) "[Href $]".
    iDestruct "Href" as (p [Hu Hnz]) "[%Heq Hactive]". subst p.
    destruct (val_of_to_loc _ _ Hu) as [Hu'|[_ Hp]]; last by rewrite Hp in Hnz.
    iFrame "Hactive". iPureIntro. split; done.
  Qed.

  Lemma saved_error_reference pool u :
    saved_error pool u -∗
    exception_reference (error_owner r interp cls) (Some (selected_error interp pool)) u.
  Proof.
    iIntros "[%Hu H]". destruct Hu as [-> Hnz]. iExists (selected_error interp pool).
    iSplit; first by rewrite val_to_of_loc. by iFrame.
  Qed.

  (* On a retry the reserve has already been consumed once. Even the
     two singleton references have separate ownership obligations. *)
  Definition after_retry (P : reserve_world -> val -> iProp Σ) pool (written : option val) v : iProp Σ :=
    match written with
    | None => (⌜∃ p, pointer_value v (Some p)⌝ ∗ P pool v)%I
    | Some u => (saved_error pool u ∗ P (consume_reserve pool) v)%I
    end.
End Take.

Lemma retry_selection interp pool :
  selected_error interp (consume_reserve pool) =
    match free_errors pool with
    | _ :: p :: _ => p
    | _ => last_resort interp
    end.
Proof. destruct pool as [[|p [|q rest]] xs]; done. Qed.
