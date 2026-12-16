From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GraphEdit Result Effects EffectTrace Exception
  RetryOnce TruncGraph TruncCapture TruncRetry.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership GraphEdit Publication
  RootedOperation PublishedExecution Indicator RetryCall ObjectCall Realization
  TruncCapture TruncRuns.

Section Retry.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable how : recovery.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation handle := (logical_handle hold).
  Local Notation owned := (owned_binding (E:=nat) (@eq (option nat)) handle).
  Local Notation ignore := (λ _ : unit, @None nat).

  Definition reset w (err : option nat) :=
    match err with None => w | Some e => cleared how e w end.
  Definition clear : binding Σ unit unit :=
    edit_step γ heap η (λ _ w err, (tt,reset w err,None)) ignore ignore.
  Definition retry := retry_call (entry γ η) clear.
  Definition visible := publish_binding retry publish_logical.

  Lemma clear_ok : ⊢ clear_spec current (dismiss how) clear.
  Proof.
    iIntros "!>" (w err) "Hw". iApply (run_edit γ heap η
      (λ _ : unit, λ w err, (tt,reset w err,None)) ignore ignore tt w err _
      with "Hw []"); [|done|done|done|].
    - change (graph_edit (heap w) (heap (reset w err))).
      destruct err; [apply clear_edit|apply SameGraph].
    - iIntros "Hw _". iExists (reset w err). iFrame. by destruct err.
  Qed.

  Theorem retry_ok : ⊢ rooted_operation current hold (attempt how) retry.
  Proof.
    iApply (implement_retry current hold hold convert (dismiss how) (entry γ η) clear).
    - iApply entry_ok.
    - iApply clear_ok.
  Qed.

  Lemma published_retry :
    ⊢ unary_spec current handle (attempt how) (owned visible).
  Proof.
    iApply (publish_rooted current hold (@eq (option nat)) handle publish_logical
      (attempt how) retry).
    - iApply logical_publication.
    - iApply retry_ok.
  Qed.

  Theorem run_retry m :
    hold receiver -∗ current (start m) None ==∗
    hold receiver ∗ success_refs hold (retry_output how m) ∗
    current (retry_scene how m) (pending (retry_output how m)).
  Proof.
    have Hrun : realizable visible.
    { apply realize_logical, realize_retry; [exact (realize_entry γ η)|apply realize_edit]. }
    iIntros "Hx Hw".
    iApply (execute_returning current hold visible receiver (attempt how receiver)
      receiver (start m) _ _ Hrun (retry_behavior how m)).
    iPoseProof published_retry as "#Hapi". by iApply ("Hapi" with "[Hx] Hw"); iFrame.
  Qed.
End Retry.

Section Closed.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Notation current γ η := (edit_state γ heap η).

  Theorem all_retries how m :
    ⊢ |==> ∃ γ η, root γ receiver ∗ success_refs (root γ) (retry_output how m) ∗
      current γ η (retry_scene how m) (pending (retry_output how m)).
  Proof.
    iMod (bootstrap m) as (γ η) "[Hx Hw]".
    iMod (run_retry γ η how m with "Hx Hw") as "H". by iExists γ,η.
  Qed.

  Corollary recovered_by_clear :
    ⊢ |==> ∃ γ η, root γ receiver ∗ root γ seventy_two ∗
      current γ η (Scene BadGetter true false
        [Bind original; Release getter_error None; Bind replacement; Warning; Invoke newer]) None.
  Proof. exact (all_retries Rebind BadGetter). Qed.

  Corollary repeated_failure :
    ⊢ |==> ∃ γ η, root γ receiver ∗ current γ η
      (Scene BadGetter false false [Bind original; Release getter_error None; Bind original])
      (Some getter_error).
  Proof.
    iMod (all_retries Keep BadGetter) as (γ η) "[Hx [_ Hw]]".
    by iExists γ,η; iFrame.
  Qed.
End Closed.
