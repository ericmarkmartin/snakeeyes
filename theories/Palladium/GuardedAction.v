From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources ActionUpdate
  CallbackRefinement.

(* A specification may apply to many possible states. A client can
   prove that only a smaller domain occurs at one call site, such
   as lists with a particular published payload. *)
Section Domain.
  Context {W Id A : Type}.
  Variable P : Id -> W -> Prop.
  Implicit Types (spec impl : runtime_action W Id A).

  Definition action_on spec x w out after := P x w ∧ spec x w out after.

  Lemma agrees_on spec impl :
    (∀ x w, P x w -> ∀ out after, impl x w out after <-> spec x w out after) ->
    implements_action (action_on spec) impl.
  Proof.
    intros Hagree x w (out & after & HP & Hstep).
    split.
    - exists out, after. by apply (Hagree x w HP).
    - intros r next Hrun. split; first done. by apply (Hagree x w HP).
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).

  (* The precondition must follow from the owned resources at the
     actual starting world. Recovering a graph update uses a proof
     for every machine token, as in operation_update. *)
  Lemma operation_on spec impl Γ x K :
    implements_action (action_on spec) impl ->
    (∀ w, root γ x -∗ core w None -∗ evidence Γ w -∗ ⌜P x w⌝) ->
    (∀ δ, operation_typed γ δ heap extra spec Γ x K) ->
    ∀ δ, operation_typed γ δ heap extra impl Γ x K.
  Proof.
    intros Himpl Hguard Hop δ. eapply operation_refines; first exact Himpl.
    have Hupdate := proj1 (operation_update γ heap extra spec Γ x K) Hop.
    apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iDestruct (Hguard w with "Hx Hw Henv") as %HP.
    iDestruct (Hupdate w with "Hx Hw Henv") as "[%Hen Hstep]".
    iSplit.
    - iPureIntro. destruct Hen as (out & after & Hrun). by exists out, after.
    - iIntros (out after [_ Hrun]). by iApply "Hstep".
  Qed.
End Domain.
