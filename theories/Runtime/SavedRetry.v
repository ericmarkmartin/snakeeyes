From Stdlib Require Import ssreflect.
From stdpp Require Import tactics.
From SnakeEyes.Runtime Require Import Result Effects RetryOnce.

Section SavedRetry.
  Context {W A E : Type}.
  Variable attempt : effect W A E.

  (* Taking the indicator moves the first error to an owned output.
     It leaves the effects of the failed call visible to the retry. *)
  Definition saved_retry w (saved : option E) out after :=
    match saved with
    | None => (∃ x, out = Returned x) ∧ attempt w out after
    | Some first => ∃ mid, attempt w (Raised first) mid ∧ attempt mid out after
    end.

  Lemma saved_retry_raised w saved last after :
    saved_retry w saved (Raised last) after <->
      ∃ first mid, saved = Some first ∧ attempt w (Raised first) mid ∧
        attempt mid (Raised last) after.
  Proof. destruct saved; simpl; naive_solver. Qed.

  Lemma saved_retry_returned w saved x after :
    saved_retry w saved (Returned x) after <->
      (saved = None ∧ attempt w (Returned x) after) ∨
      ∃ first mid, saved = Some first ∧ attempt w (Raised first) mid ∧
        attempt mid (Returned x) after.
  Proof. destruct saved; simpl; naive_solver. Qed.

  (* Forgetting the saved identity gives the retry-once relation with
     no release step. This is a projection of the trace only. The caller
     still owns the saved reference. *)
  Lemma saved_retry_projection w out after :
    (∃ saved, saved_retry w saved out after) <->
      retry_once attempt (λ _ mid fresh, fresh = mid) w out after.
  Proof.
    split.
    - intros [[first|] H].
      + destruct H as (mid & Hfirst & Hlast).
        right. exists mid. split; last done. by exists first, mid.
      + destruct H as [[x Hx] H]. left. by exists x.
    - intros [(x & Hx & H)|(fresh & (first & mid & Hfirst & ->) & Hlast)].
      + exists None. split; last done. by exists x.
      + exists (Some first), mid. done.
  Qed.
End SavedRetry.
