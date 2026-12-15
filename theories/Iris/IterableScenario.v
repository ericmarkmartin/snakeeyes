From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ConsumeIterator IterableSet
  IterableScenario IterableChecks.
From SnakeEyes.Iris Require Import Contract Effects Keyed Methods OperatorPhase
  Publication RootedOperation Ownership IteratorNext ExceptionFilter LengthConversion
  GraphTransition IterablePool IterableSet Realization.
From SnakeEyes.Runtime Require Import Collections.
From SnakeEyes.Iris Require Import BoundedLoop ConsumeIterator IterableBindings
  ObjectCall Collections RealizePublication RealizeEffects RealizeOwned.

Section Execute.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable p : phase.
  Local Notation runtime := (state (W := world) γ pool η).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation m := (constructor p).
  Local Notation stream := (protocol p).
  Local Notation witness := (λ x : obj, ⌜x = Source⌝%I).
  Local Notation input := (argument hold witness).
  Local Notation compose := (step (next γ η p) (put γ η) (drop γ η)).
  Local Notation fallback := (pure_binding (λ _ : obj * obj, tt)).

  (* The script yields one ordinary item, followed by an end, an
     exception, or a rejected item. A second back edge is impossible. *)
  Definition fill := use_iterator (get γ η p) (unroll compose fallback 2).

  Lemma fill_ok : ⊢ consume_spec stream runtime hold (legal p) fill.
  Proof.
    iApply (bounded_consume stream runtime hold (legal p)
      (next γ η p) (put γ η) (drop γ η) has unrestricted (get γ η p)
      fallback 2 rank (safe_consumer p)
      (λ x it w after _, rank_step p x it w after)
      (λ x it w _, rank_bound x it w) with "[] [] [] []").
    - iApply get_ok.
    - iApply next_ok.
    - iApply put_ok.
    - iApply drop_ok.
  Qed.

  Definition published frozen :=
    publish_binding (construct (alloc γ η p) fill (seal γ η) (drop γ η) frozen)
      publish_logical.

  Lemma public_spec frozen :
    ⊢ set_new_spec (model p) runtime input frozen
      (owned_binding (@eq (option obj)) loan (published frozen)).
  Proof.
    iApply (implement_constructor m base runtime hold witness (alloc γ η p) fill
      (seal γ η) (drop γ η) (@eq (option obj)) loan publish_logical frozen
      with "[] [] [] [] [] []").
    - iIntros "!>" (src w) "-> _". iPureIntro. by intros x mid _.
    - iApply alloc_ok.
    - iApply fill_ok.
    - iApply seal_ok.
    - iApply drop_ok.
    - iApply logical_publication.
  Qed.

  Lemma realize_published frozen : realizable (published frozen).
  Proof.
    apply realize_publication; last apply realize_logical.
    apply realize_construct.
    - apply realize_call.
    - apply realize_iterator; first apply realize_call.
      apply realize_unroll; last apply realize_pure.
      apply realize_step; [apply realize_next|apply realize_call|apply realize_transition].
    - apply realize_transition.
    - apply realize_transition.
  Qed.

  Lemma execute frozen w :
    hold Source -∗ runtime w None ==∗
    ∃ value, result_reference (@eq (option obj)) loan (expected p frozen w).1 value ∗
      hold Source ∗ runtime (expected p frozen w).2 (pending (expected p frozen w).1).
  Proof.
    iIntros "Hsrc Hw".
    iPoseProof (public_spec frozen) as "#Hapi".
    iPoseProof ("Hapi" $! Source (Some Source) w with "[Hsrc] Hw") as "H"; first by iFrame.
    iMod (run_owned _ _ _ _ _ (realize_published frozen) with "H")
      as (out value) "[Href Hpost]".
    iDestruct "Hpost" as (after Hrun) "[(_ & Hsrc & _) Hw]".
    apply (scenario p frozen w) in Hrun as [-> ->].
    iModIntro. iExists value. by iFrame.
  Qed.
End Execute.

Section Example.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.

  Lemma all_cases p frozen :
    ⊢ |==> ∃ γ η value,
      result_reference (@eq (option obj)) (logical_handle (root γ))
        (expected p frozen []).1 value ∗ root γ Source ∗
      state γ pool η (expected p frozen []).2 (pending (expected p frozen []).1).
  Proof.
    iMod (initialize []) as (γ η) "[Hw Hsrc]".
    iMod (execute γ η p frozen [] with "Hsrc Hw") as (value) "H".
    iModIntro. by iExists γ,η,value.
  Qed.
End Example.
