From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects VectorArguments VectorCall
  ObjectArguments StackCall ArgumentStack.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Loan LoanList Ownership
  Methods ObjectCall Publication RootList Realization RealizeEffects RealizeResult BindingScope
  VectorArguments ObjectArguments CoveredLoans CoveredRoots ArgumentStack StackEntry.

Section Dispatch.
  Context {W Key Slot E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of v) rest).
  Local Notation hold := (root γ).
  Local Notation result := (api_result Id E).
  Variable kind : vector_entry.
  Variable worker : binding Σ (Id * vector_args Id) result.
  Local Notation service := (stack_service v mem runtime hold kind worker).

  Definition positional := scoped (pass (λ xs, VectorArgs xs []) kind worker).

  (* Start the logical operation only after all handles have been read.
     The name and every forwarded or skipped occurrence have a private
     root. Return all those roots before publishing the result. *)
  Lemma invoke_live args w :
    eligible v kind w args -> Forall (live (heap_of v w)) args ->
    service -∗ runtime w None -∗
    run_effect runtime positional args (invoke_stack v mem kind args) w
      (λ out _, success_refs hold out).
  Proof.
    iIntros (Hok Hlive) "#Hservice Hw".
    destruct (arrange kind args) as [[f xs]|] eqn:Harr.
    2: { by destruct kind, args as [|p [|x tail]]. }
    rewrite -(arrange_members _ _ _ _ Harr) in Hlive.
    have Htail : Forall (live (heap_of v w)) xs by apply Forall_cons in Hlive as [_ ?].
    have Hready := eligible_ready v _ _ _ _ _ Hok Harr Htail.
    iMod (lend_live γ (heap_of v) rest _ _ Hlive with "Hw") as "([Hf Ha] & Hw & Hclose)".
    iModIntro. rewrite (pass_ready _ _ _ _ _ _ _ Harr) /invoke_stack /through Harr.
    iPoseProof ("Hservice" $! f (VectorArgs xs []) w with "[//] Hf [Ha] Hw") as "H".
    { by rewrite /VectorForward.vector_refs /vector_members /vector_values /= !right_id_L. }
    iApply (run_wand worker with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Ha & Hv) Hw]".
    iMod ("Hclose" with "[Hf Ha] Hw") as "Hw".
    { iFrame "Hf". by iEval (rewrite /VectorForward.vector_refs /vector_members /vector_values
        /= !right_id_L) in "Ha". }
    iModIntro. iExists after. by iFrame.
  Qed.

  Context {Handle V ReturnHandle : Type}.
  Variable receive : Handle -> Id -> iProp Σ.
  Variable read : binding Σ Handle Id.
  Variable publish : binding Σ result V.
  Variable denotes : V -> option ReturnHandle -> Prop.
  Variable owns : ReturnHandle -> Id -> iProp Σ.

  Definition raw_call :=
    loan_binding (list_binding read) (publish_binding positional publish).
  Definition exported := owned_binding (E:=E) denotes owns raw_call.

  Theorem export_stack arity :
    loan_spec runtime receive hold read -∗ service -∗ publication_spec runtime hold denotes owns publish -∗
    stack_arguments v mem runtime receive kind arity exported.
  Proof.
    iIntros "#Hread #Hservice #Hpublish !>" (args loans w [_ [Hcover Hok]]) "Hl Hw".
    iPoseProof (resolve_covered read runtime receive hold (λ w, live (heap_of v w))
      args loans w Hcover with "Hread [] Hl Hw") as "H"; first iApply read_live.
    iApply (run_wand (list_binding read) with "H"). iIntros (xs) "(%Hxs & Hl & Hw)".
    destruct Hxs as [-> Hlive].
    iApply (publish_run runtime hold denotes owns positional publish args.*2
      (invoke_stack v mem kind args.*2) w (λ _ _, borrowed_list receive loans) with "Hpublish").
    iApply (run_effect_frame with "Hl"). by iApply (invoke_live _ _ Hok Hlive with "Hservice Hw").
  Qed.

  Lemma realize_raw :
    realizable read -> realizable worker -> realizable publish -> realizable raw_call.
  Proof.
    intros Hread Hworker Hpublish. apply realize_loan.
    - by apply realize_list_binding.
    - apply realize_publication; last done. by apply realize_scoped, realize_pass.
  Qed.

  Theorem realize_export :
    realizable read -> realizable worker -> realizable publish ->
    realizes_with exported (λ out, ∃ x, result_reference denotes owns out x)%I.
  Proof.
    intros Hread Hworker Hpublish. by apply realize_reference, realize_raw.
  Qed.
End Dispatch.
