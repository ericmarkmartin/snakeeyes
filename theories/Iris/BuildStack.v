From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildCollect BuildStack.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain BuildCollect.

Section Stack.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable svc : services Σ O E.
  Local Notation result := (api_result O E).
  Local Notation task := (job Σ W O E).
  Local Notation step := (program Σ result).
  Local Notation drain := (BuildDrain.spec m replace runtime hold raised svc).
  Variable apply_to : list O -> effect W O E.
  Variable complete : list O -> step.

  Definition private (xs : list O) (_ : nat) := ([∗ list] x ∈ xs, hold x)%I.
  Definition push : binding Σ (list O * O) (list O) :=
    dispatch (λ a, finish (a.1 ++ [a.2])).
  Definition abort : binding Σ (list O * E) unit :=
    dispatch (λ a, release_all svc a.1).

  Lemma push_ready :
    ⊢ write_spec append runtime hold private push.
  Proof.
    iIntros "!>" (r n x w) "Hr Hx Hw". iExists w. iSplit; first done.
    rewrite /private big_sepL_app /=. by iFrame.
  Qed.

  Lemma abort_ready :
    drop_spec m runtime hold svc -∗ cancel_spec (dispose m) runtime private abort.
  Proof.
    iIntros "#H !>" (r n w e) "Hr Hw".
    by iApply (release_roots m runtime hold svc r e w with "H Hr Hw").
  Qed.

  Definition stack_ops (steps : list step) := collect_ops svc push abort complete steps [].
  Variable guard : iProp Σ.
  Definition stacked (jobs : list task) :=
    Job (stack m replace apply_to (action <$> jobs)) (stack_ops (code <$> jobs)) (returned jobs ∗ guard).

  Theorem prepare_stack jobs :
    drain -∗ complete_spec apply_to runtime hold private complete guard -∗
    prepared runtime hold jobs -∗ guard -∗ ready runtime hold (stacked jobs).
  Proof.
    iIntros "#Hsvc #Hdone Hjobs Hg" (w) "Hw".
    iPoseProof "Hsvc" as "(_ & _ & _ & #Hdrop)".
    iApply (run_collect m replace append (dispose m) apply_to runtime hold raised private
      svc push abort complete guard jobs [] w with "Hsvc [] [] Hdone Hjobs [] Hg Hw").
    - iApply push_ready.
    - by iApply abort_ready.
    - by rewrite /private big_sepL_nil.
  Qed.
End Stack.
