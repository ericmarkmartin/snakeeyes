From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Resources DecisionTyping DecisionObject
  ReturnObject ReturnTyping ReturnCalls Select.

Section Selection.
  Context {W Slot Label F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id), !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation env := (environment Σ W Id).
  Local Notation check := (object_decision_typed m ask γ δ heap extra).
  Implicit Types (Γ : env) (D : bool -> env) (P : bool -> Prop)
    (Q : W -> api_result Id Id -> iProp Σ).

  (* The primitive has to restore both local identities, but the
     evidence can change differently on each branch. *)
  Lemma select_local_typed Γ D P zs test i yes no x y n Q :
    names Γ !! i = Some x -> names Γ !! yes = Some y -> names Γ !! no = Some n ->
    (∀ token, operation_typed γ token heap extra (ask test) Γ x
      (decision_post D P (on_raise Q))) ->
    (∀ b, P b -> names (D b) = names Γ) ->
    (∀ b, P b -> ∀ w, evidence (D b) w ⊢ Q w (Returned (if b then y else n))) ->
    check Γ zs (select_local test i yes no) Q.
  Proof.
    intros Hi Hy Hn Hask Hnames Hpost.
    eapply object_decision; [exact Hi|exact Hask|exact Hnames|].
    intros b Hb. specialize (Hpost b Hb). specialize (Hnames b Hb).
    destruct b; apply object_leaf.
    - apply type_return_object with (x := y); [by rewrite Hnames|exact Hpost].
    - apply type_return_object with (x := n); [by rewrite Hnames|exact Hpost].
  Qed.

  Lemma short_circuit_typed Γ D P zs how test x y Q :
    names Γ = [y;x] ->
    (∀ token, operation_typed γ token heap extra (ask test) Γ x
      (decision_post D P (on_raise Q))) ->
    (∀ b, P b -> names (D b) = names Γ) ->
    (∀ b, P b -> ∀ w, evidence (D b) w ⊢ Q w (operand_result how x y (Returned b))) ->
    check Γ zs (short_circuit how test) Q.
  Proof.
    intros Hnames Hask Hidentity Hpost.
    apply (select_local_typed Γ D P zs test 1 _ _ x
      (operands how x y).1 (operands how x y).2 Q).
    - by rewrite Hnames.
    - by rewrite Hnames; destruct how.
    - by rewrite Hnames; destruct how.
    - exact Hask.
    - exact Hidentity.
    - exact Hpost.
  Qed.
End Selection.
