From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length.
From SnakeEyes.Iris Require Import Contract Ownership Publication Size.
From SnakeEyes.Palladium Require Import Language Binding Expression ScalarClosure
  ScalarService TransitionDispatch.

Section Slot.
  Context {W Slot : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable max : Z.
  Variable lookup : W -> Id -> option Slot.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation scalar := (length_value max).
  Local Notation selected := (transition_selected (A:=scalar) runtime hold lookup).

  (* The slot may be valid only for a particular receiver or
     class. Late dispatch supplies exactly the required evidence. *)
  Theorem scalar_selected `{EqDecision Name}
      (api : expression_runtime W Id) (c : scalar_closure Name Id) s :
    (∀ x w, lookup w x = Some s -> scalar_ready api max γ heap extra c x w) ->
    selected (Some s) (scalar_method api max c).
  Proof.
    intros Hready. apply selected_iff. intros x w Hlookup.
    iApply (scalar_service api max γ heap extra c x w (Hready x w Hlookup)).
  Qed.

  (* A common missing-method profile uses a preallocated exception.
     The more general dispatch result below also accepts allocating
     or effectful error paths with the corresponding selected proof. *)
  Lemma scalar_missing err :
    (∀ x w, lookup w x = None -> live (heap w) err) ->
    (∀ x w, lookup w x = None -> extra w None ==∗ extra w (Some err)) ->
    selected None (missing_action (λ _ w e t, e = err ∧ t = w)).
  Proof.
    intros Hlive Hextra. apply selected_iff. intros x w Hmissing.
    iIntros "Hx [[%rs [Hs _]] He]". iSplit.
    - iPureIntro. by exists (Raised err), w, err.
    - iIntros (r t (e & -> & -> & ->)).
      iMod (Hextra x w Hmissing with "He") as "He".
      iMod (root_acquire _ _ _ _ (Hlive x w Hmissing) with "Hs") as "[Hs Herr]".
      iModIntro. iFrame "Hx He". iExists _. by iFrame.
  Qed.

  Variable missing : Id -> W -> Id -> W -> Prop.
  Variable invoke : Slot -> Id -> effect W scalar Id.
  Local Notation action := (length_call max lookup missing invoke).

  Theorem size_from_slots δ :
    (∀ s, selected (Some s) (invoke s)) ->
    selected None (missing_action missing) ->
    ⊢ generic_size_spec max lookup missing invoke
      (physical δ runtime) (logical_handle hold) (transition_binding δ action).
  Proof.
    intros Hslots Hfallback. iApply implement_action.
    iApply (dispatch_transition _ _ _ _ _ Hslots Hfallback).
  Qed.
End Slot.
