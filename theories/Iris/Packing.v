From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction Objects
  SequenceStorage BuilderProfile TuplePack Packing.
From SnakeEyes.Iris Require Import Contract Effects EffectConsequence ArgumentList
  Ownership Loan LoanList CoveredLoans Methods ObjectCall Publication
  Realization RealizeEffects RealizeResult TuplePack PackState PackBuilder.

Section Count.
  Context {Σ : gFunctors} {N H R : Type}.
  Variable count : N -> Z -> Prop.
  Variable call : binding Σ (list H) R.
  Definition counted : binding Σ (N * list H) R.
  Proof.
    refine {| run := λ p Φ,
      (⌜count p.1 (Z.of_nat (length p.2))⌝ ∗ run call p.2 Φ)%I |}.
    iIntros (p Φ Ψ) "[$ H] Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_counted : realizable call -> realizable counted.
  Proof. iIntros (Hcall p Φ) "[_ H]". by iApply Hcall. Qed.
End Count.

Section Binding.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)} {N Handle V P : Type}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation model := (storage_packing (builder_effects policy) empty).
  Local Notation hold := (root γ).
  Local Notation worker := (build policy γ η ρ empty).
  Local Notation result := (api_result Id Id).
  Variable count : N -> Z -> Prop.
  Variable receive : Handle -> Id -> iProp Σ.
  Variable read : binding Σ Handle Id.
  Variable give : binding Σ result V.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> Id -> iProp Σ.
  Local Notation inputs := (loan_spec state receive hold read).
  Local Notation output := (publication_spec state hold denotes owns give).

  Definition raw_pack :=
    counted count (loan_binding (list_binding read) (publish_binding worker give)).
  Definition entry := owned_binding (E:=Id) denotes owns raw_pack.

  Lemma realize_raw : realizable read -> realizable give -> realizable raw_pack.
  Proof.
    intros Hread Hgive. apply realize_counted, realize_loan.
    - by apply realize_list_binding.
    - apply realize_publication; [apply realize_build|done].
  Qed.

  Lemma realize_pack :
    realizable read -> realizable give ->
    realizes_with entry (λ out, ∃ v, result_reference denotes owns out v)%I.
  Proof. intros Hread Hgive. by apply realize_reference, realize_raw. Qed.

  (* Compute identities and liveness once, before allocating. The
     private builder adds graph edges for every occurrence. The caller
     can use just one loan to justify multiple copies of a pointer. *)
  Definition certified items : effect (sequence_world Id) Id Id :=
    λ w out after, pack model items w out after ∧ packing policy empty items w out after.

  Lemma run_pack n args loans w :
    count n (Z.of_nat (length args)) -> covers loans args ->
    inputs -∗ output -∗ borrowed_list receive loans -∗ state w None -∗
    run_effect state entry (n,args.*1) (certified args.*2) w
      (λ _ _, borrowed_list receive loans).
  Proof.
    iIntros (Hn Hcover) "#Hread #Hgive Hl Hw".
    iSplit; first by iPureIntro; rewrite length_fmap.
    iPoseProof (resolve_covered read state receive hold (λ w, live (sequence_heap w))
      args loans w Hcover with "Hread [] Hl Hw") as "H"; first iApply item_live.
    iApply (run_wand (list_binding read) with "H"). iIntros (xs) "(%Hxs & Hl & Hw)".
    destruct Hxs as [-> Hlive].
    iDestruct (empty_contents with "Hw") as %Hempty.
    iDestruct (known_class with "Hw") as %Hcls.
    have Hitems : items_live w args.*2 by exact (proj1 (Forall_forall _ _) Hlive).
    iApply (publish_run state hold denotes owns worker give args.*2 (certified args.*2) w
      (λ _ _, borrowed_list receive loans) with "Hgive").
    iApply (run_effect_frame with "Hl").
    iPoseProof (run_build policy γ η ρ empty _ _ Hitems with "Hw") as "H".
    iApply (run_effect_weaken with "H"). intros out after Hstep. split; last done.
    by apply (refines policy empty _ _ _ _ Hempty Hcls Hitems Hstep).
  Qed.

  Theorem implements_pack arity :
    inputs -∗ output -∗ pack_spec model state receive count arity entry.
  Proof.
    iIntros "#Hread #Hgive !>" (n args loans w [<- [Hn Hcover]]) "Hl Hw".
    iPoseProof (run_pack _ _ _ w Hn Hcover with "Hread Hgive Hl Hw") as "H".
    iApply (run_effect_weaken with "H"). intros out after [Hstep _]. done.
  Qed.
End Binding.
