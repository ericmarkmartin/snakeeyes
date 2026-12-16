From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram
  PreserveError CountedRecovery.
From SnakeEyes.Iris Require Import Contract Argument Loan ScalarLoan Ownership OnFailure
  PreserveError CountedTransition RegisteredReply Realization.

Section Accounting.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation current := (registered γ pool η).
  Local Notation hold := (root γ).
  Local Notation step := (counted_step γ pool η).

  Definition take_step (_ : Id) (s : S) (_ : option Id) := (tt,s,@None Id).
  Definition take := dependent_binding (λ old,
    step take_step (λ _,None) (λ _,Some old)).

  Lemma implement_take :
    ⊢ save_spec current hold save take.
  Proof.
    iIntros "!>" (old [s rs]) "Hw".
    iDestruct (pending_live γ pool η s rs (Some old) with "Hw") as %He.
    iApply (run_counted γ pool η take_step (λ _,None) (λ _,Some old)
      old s rs (Some old) _ with "Hw []"); [done|done|done|].
    iIntros "Hw Hold". iExists (s,rs ⊎ {[+ old +]}). by iFrame.
  Qed.

  Lemma realize_take : realizable take.
  Proof.
    intros old Φ. exact (realize_counted γ pool η take_step
      (λ _,None) (λ _,Some old) old Φ).
  Qed.

  Variable merge : Id -> Id -> S -> Id * S.
  Definition safe := ∀ old other s,live pool old -> live pool other ->
    live pool (merge old other s).1.
  Definition merge_step (a : Id * option Id) s (_ : option Id) :=
    let r := resume merge a.1 a.2 s in (r.1,r.2,Some r.1).
  Definition finish_entry := step merge_step (λ a,Some a.1) (λ _,None).

  Lemma implement_finish :
    safe -> ⊢ finish_spec current hold (finish (report merge)) finish_entry.
  Proof.
    intros Hsafe. iIntros "!>" (old err [s rs]) "Hold Hw".
    iDestruct (pending_live γ pool η s rs err with "Hw") as %He.
    iDestruct "Hw" as "(Hs & Hv & Herr)".
    iDestruct (root_live with "Hs Hold") as %Hlive.
    iApply (run_counted γ pool η merge_step (λ a,Some a.1) (λ _,None)
      (old,err) s rs err _ with "[Hs Hv Herr] Hold").
    - destruct err as [other|]; [by apply Hsafe|done].
    - done.
    - by iFrame.
    - iIntros "Hw _". iExists ((resume merge old err s).2, rs ∖ {[+ old +]}).
      iFrame. iPureIntro. split; [apply reply_ok|done].
  Qed.

  Lemma realize_finish : realizable finish_entry.
  Proof. apply realize_counted. Qed.

  Variable input : A -> iProp Σ.
  Variable cleanup : A -> effect (world S Id) unit Id.
  Variable call : binding Σ A (api_result unit Id).
  Definition recover := handler take call finish_entry.

  Theorem implement :
    safe -> loan_operation current input scalar cleanup call -∗
    handler_spec current input (λ a,preserve save (cleanup a) (finish (report merge))) recover.
  Proof.
    iIntros (Hsafe) "Hcall". iApply (implement_handler current hold input save
      (finish (report merge)) cleanup take call finish_entry with "[] Hcall []").
    - iApply implement_take.
    - iApply (implement_finish Hsafe).
  Qed.

  Lemma realize : realizable call -> realizable recover.
  Proof. intros Hcall. apply realize_handler; [apply realize_take|done|apply realize_finish]. Qed.
End Accounting.
