From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Length Truth.
From SnakeEyes.Iris Require Import Contract Ownership Publication Size Truth.
From SnakeEyes.Palladium Require Import Language Binding Resources Decision DecisionTyping QueryTransfer.

(* A single test label suffices for truth. Other decision languages
   may interleave this query with different tests. *)
Definition if_truth {F} i (yes no : decision unit F) := IfObject tt i yes no.

Section Truth.
  Context {W Id Slot : Type} {limit : Z}.
  Variable lookup : W -> Id -> option Slot * option Slot.
  Variable test : Slot -> runtime_action W Id bool.
  Variable count : Slot -> runtime_action W Id (length_value limit).
  Local Notation truth := (truth_call lookup test count).
  Local Notation route w x := (select_truth (lookup w x)).

  Definition ask_truth (_ : unit) : runtime_action W Id bool := truth.

  Lemma bool_edge x w s out after :
    route w x = BoolSlot s ->
    (truth x w out after <-> test s x w out after).
  Proof.
    intros Hr. split; last by intros Hstep; eapply TruthBool.
    intros Hstep. destruct Hstep; congruence.
  Qed.

  Lemma count_edge x w s out after :
    route w x = LengthSlot s ->
    (truth x w out after <-> ∃ r, count s x w r after ∧ out = length_truth r).
  Proof.
    intros Hr. split; last by intros (r & Hstep & ->); eapply TruthLength.
    intros Hstep. destruct Hstep as [|t r after Ht Ha|]; try congruence.
    assert (t = s) by congruence. subst t. by exists r.
  Qed.

  Lemma default_edge x w out after :
    route w x = DefaultTrue ->
    (truth x w out after <-> out = Returned true ∧ after = w).
  Proof.
    intros Hr. split; last by intros [-> ->]; constructor.
    intros Hstep. by eapply truth_default_result.
  Qed.

  Section Entry.
    Context `{!ghost_varG Σ (machine_state W Id)}.
    Variable δ : gname.

    Definition truth_entry := transition_binding δ truth.

    Lemma implement_truth_entry runtime hold :
      supports_action truth runtime hold -∗
      generic_truth_spec lookup test count (physical δ runtime)
        (logical_handle hold) truth_entry.
    Proof. apply implement_action. Qed.
  End Entry.

  Section Typing.
    Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
    Variable γ : object_names.
    Variable heap : W -> object_heap Id.
    Variable extra : W -> option Id -> iProp Σ.
    Local Notation core := (graph_runtime heap γ id extra).
    Variable Γ : environment Σ W Id.
    Variable x : Id.
    Variable L : W -> api_result bool Id -> iProp Σ.
    Local Notation selected t := (∀ w, core w None -∗ evidence Γ w -∗ ⌜route w x = t⌝).
    Local Notation proves := (∀ δ, operation_typed γ δ heap extra truth Γ x L).

    Lemma truth_by_contract δ (P : W -> Prop) :
      (⊢ generic_truth_spec lookup test count (physical δ core)
        (logical_handle (root γ)) (truth_entry δ)) ->
      (∀ w, core w None -∗ evidence Γ w -∗ ⌜P w⌝) ->
      (∀ w out after, P w -> truth x w out after -> evidence Γ w -∗ L after out) ->
      operation_typed γ δ heap extra truth Γ x L.
    Proof. apply typed_by_contract. Qed.

    Lemma truth_by_bool s :
      selected (BoolSlot s) ->
      (∀ δ, operation_typed γ δ heap extra (test s) Γ x L) -> proves.
    Proof.
      intros Hroute. eapply (transfer_query γ heap extra (test s) truth Γ x L L id);
        [exact Hroute| |done|by iIntros (w r) "$"].
      intros w out after Hr. rewrite (bool_edge _ _ _ _ _ Hr).
      split; [by exists out|by intros (r & ? & ->)].
    Qed.

    Lemma truth_by_length s K :
      selected (LengthSlot s) ->
      (∀ w r, K w r -∗ L w (length_truth r)) ->
      (∀ δ, operation_typed γ δ heap extra (count s) Γ x K) -> proves.
    Proof.
      intros Hroute. eapply (transfer_query γ heap extra (count s) truth Γ x K L length_truth);
        [exact Hroute| |by intros []].
      intros w out after Hr. by apply count_edge.
    Qed.

    Lemma truth_by_default :
      selected DefaultTrue -> (∀ w, evidence Γ w -∗ L w (Returned true)) -> proves.
    Proof.
      intros Hroute Hpost δ. apply typed_by_update. iIntros (w) "Hx Hw Henv".
      iAssert ⌜route w x = DefaultTrue⌝%I as %Hr.
      { by iApply (Hroute w with "Hw Henv"). }
      iSplit.
      { iPureIntro. exists (Returned true), w. by constructor. }
      iIntros (out after Ha). apply (default_edge _ _ _ _ Hr) in Ha as [-> ->].
      iModIntro. iFrame. by iApply Hpost.
    Qed.
  End Typing.
End Truth.
