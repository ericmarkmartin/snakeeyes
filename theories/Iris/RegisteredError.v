From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Objects CacheProgram HookFetch.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan IteratorAcquisition
  Ownership CountedTransition RegisteredReply Realization.

Section Supply.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {S : Type} `{!ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation current := (registered γ pool η).

  (* The replacement can be the original error or an already rooted
     object. counted_step accounts for the indicator separately. *)
  Section Primitive.
    Context {A B : Type}.
    Variable make : A -> S -> Id * S.
    Variable view : Id -> B.
    Definition ready := ∀ a s,live pool (make a s).1.
    Definition set_indicator a s (_ : option Id) :=
      let r := make a s in (view r.1,r.2,Some r.1).
    Definition report := counted_step γ pool η set_indicator (λ _,None) (λ _,None).

    Lemma realize_report : realizable report.
    Proof. apply realize_counted. Qed.

    Lemma run_report a (w : world S Id) err Φ :
      ready -> current w err -∗
      (current ((make a w.1).2,w.2) (Some (make a w.1).1) -∗ Φ (view (make a w.1).1)) -∗
      run report a Φ.
    Proof.
      iIntros (Hlive) "Hw Hk".
      iApply (run_counted γ pool η set_indicator (λ _,None) (λ _,None)
        a w.1 w.2 err _ with "Hw []"); [by apply Hlive|done|done|].
      iIntros "Hw _". by iApply "Hk".
    Qed.
  End Primitive.

  Lemma diagnose {A} (hold : A -> iProp Σ) make matches :
    ready (A:=A * Id) make ->
    ⊢ explanation_spec current hold matches
      (λ a e,reported (counted_error (make (a,e)))) emp (report make id).
  Proof.
    intros Hlive. iIntros "!>" (a e w _) "_ Ha Hw".
    iApply (run_report make id _ _ _ _ Hlive with "Hw").
    iIntros "Hw". iExists ((make (a,e) w.1).2,w.2). by iFrame.
  Qed.

  Lemma reject_ok {A B} (hold : A -> iProp Σ) (live : B -> iProp Σ) make :
    ready make ->
    ⊢ loan_operation current hold live
      (λ a,reject (reported (counted_error (make a)))) (report make Raised).
  Proof.
    intros Hlive. iIntros "!>" (a w) "Ha Hw".
    iApply (run_report make Raised _ _ _ _ Hlive with "Hw").
    iIntros "Hw". iExists ((make a w.1).2,w.2). iFrame.
    iPureIntro. by exists (make a w.1).1.
  Qed.
End Supply.
