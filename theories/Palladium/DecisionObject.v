From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources
  Decision DecisionWP DecisionTyping DecisionSafety ReturnObject ReturnResources
  ReturnTyping ReturnCalls ReturnSafety.

(* An object-valued frame can test an object before publishing its
   result. A test requires and preserves an empty result channel.
   Its exception is returned directly to the caller. *)
Definition result_query {Label W Id} (ask : Label -> runtime_action W Id bool) test :=
  before_return (ask test).

Section Typing.
  Context {W Slot Label F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation model := (return_model m).
  Local Notation query := (result_query ask).
  Local Notation graph := (result_heap (Id := Id) heap).
  Local Notation aux := (result_extra γ extra).
  Local Notation env := (environment Σ W Id).
  Implicit Types (Γ : env) (Q : W -> api_result Id Id -> iProp Σ).

  Definition object_decision_typed Γ zs tree Q :=
    decision_typed model query γ δ graph aux (channel_context None Γ) zs tree (object_ensures Q).

  Lemma object_leaf Γ zs body Q :
    object_typed m γ δ heap extra Γ zs body Q ->
    object_decision_typed Γ zs (ThenRun body) Q.
  Proof. by apply TypeLeaf. Qed.

  Lemma object_decision `{!ghost_varG Σ (machine_state W Id)}
      Γ (D : bool -> env) (P : bool -> Prop) zs test i x yes no Q :
    names Γ !! i = Some x ->
    (∀ token, operation_typed γ token heap extra (ask test) Γ x
      (decision_post D P (on_raise Q))) ->
    (∀ b, P b -> names (D b) = names Γ) ->
    (∀ b, P b -> object_decision_typed (D b) zs (if b then yes else no) Q) ->
    object_decision_typed Γ zs (IfObject test i yes no) Q.
  Proof.
    intros Hi Hask Hnames Hnext. have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TypeDecision with (D := λ b, channel_context None (D b)) (P := P) (x := x).
    - by rewrite channel_names.
    - eapply lift_operation; [exact Hne|exact Hask|].
      intros w [b|e].
      + iIntros "[%Hb HE]". iSplit; first done.
        have Hne' : D b ≠ [].
        { rewrite -(Hnames b Hb) in Hi. by intros Hd; rewrite Hd /names /= lookup_nil in Hi. }
        rewrite (channel_evidence _ _ _ Hne'). by iFrame.
      + iIntros "HQ". iExists (Raised e). by iFrame.
    - intros b Hb. by rewrite !channel_names Hnames.
    - exact Hnext.
  Qed.

  Context `{!invGS Σ}.

  Theorem object_decision_wp Γ zs tree Q w :
    Γ ≠ [] -> object_decision_typed Γ zs tree Q ->
    list_roots γ (names Γ) -∗ evidence Γ w -∗
    machine_token δ ((w,None),None) -∗ graph_runtime heap γ id extra w None -∗
    decision_wp model query δ (enter (names Γ) zs tree) (caller_post γ δ heap extra Q).
  Proof.
    iIntros (Hne Htyped) "Hroots Henv Ht Hw".
    rewrite -(channel_names None Γ). iApply (decision_wand with "[Hroots Henv Ht Hw]").
    { iApply (decision_sound _ _ _ _ _ _ _ _ _ _ Htyped (w,None)).
      rewrite /frame channel_names (channel_evidence _ _ _ Hne) /physical empty_channel.
      by iFrame. }
    iIntros (status) "H". by rewrite -transfer_result.
  Qed.
End Typing.

Section Safety.
  Context {W Slot Label F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id)}.

  Theorem object_decision_adequacy xs zs tree w P :
    xs ≠ [] ->
    (∀ δ, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜object_decision_typed m ask γ δ heap extra Γ zs tree Q⌝ ∗
      list_roots γ xs ∗ evidence Γ w ∗ graph_runtime heap γ id extra w None ∗
      (∀ after r, graph_runtime heap γ id extra after (pending_error r) -∗
        caller_owns γ r -∗ Q after r -∗ ⌜P after r⌝)) ->
    adequate (Λ := decision_machine (return_model m) (result_query ask))
      NotStuck (enter xs zs tree) ((w,None),None) (object_exit heap P).
  Proof.
    intros Hxs Hinit.
    apply (decision_typed_adequacy (return_model m) (result_query ask) (result_heap heap) Σ).
    iIntros (δ). iMod (Hinit δ) as (γ extra Γ Q Hnames Htyped) "(Hroots & Henv & Hw & Hpost)".
    subst xs. have Hne : Γ ≠ [] by intros ->.
    iModIntro. iExists γ, (result_extra γ extra), (channel_context None Γ), (object_ensures Q).
    rewrite channel_names empty_channel (channel_evidence _ _ _ Hne).
    iFrame "Hroots Henv Hw". iSplit; first done. iSplit; first done. iSplit; first done.
    iIntros ([after channel] status) "Hw HQ". iDestruct "HQ" as (r Hdecode) "HQ".
    apply decode_object_exact in Hdecode as [Hch ->]. simpl in Hch. subst channel.
    iEval (rewrite channel_graph) in "Hw". iDestruct "Hw" as "[Hw Hr]".
    iAssert (graph_runtime heap γ id extra after (pending_error r) ∗ caller_owns γ r)%I
      with "[Hw Hr]" as "[Hw Hr]"; first by destruct r; iFrame.
    iDestruct (exit_live with "Hw Hr") as %[Hclosed Hlive].
    iDestruct ("Hpost" with "Hw Hr HQ") as %HP.
    iPureIntro. exists r. split; first by apply decode_object_exact. by destruct r.
  Qed.
End Safety.
