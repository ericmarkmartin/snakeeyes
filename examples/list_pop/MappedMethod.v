From Stdlib Require Import ZArith List.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language ReturnObject ListPop UpdateTrace NamedTrace
  ErrorMapping.
From SnakeEyes.Examples.ListPop Require Import Operation Method.

(* A caller can explain its exception representation without identifying
   all object identities with addresses. Neither direction needs an
   injective encoding to relate the method to the image of the API. *)
Section Mapped.
  Context {W Id E Slot F : Type}.
  Variable base : runtime_model W Id Slot F.
  Variable model : slice_model W Id E.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable identify : W -> E -> Id.

  Definition mapped_method : runtime_model W Id Slot Z :=
    RuntimeModel (maximum base) (lookup_length base) (missing_length base)
      (invoke_length base)
      (λ n x, identify_effect identify (delete_selected model release n x))
      (λ n x, identify_effect identify (read_selected model n x))
      (exception_instance base).

  Variable x : Id.
  Variable n : Z.
  Variable w : W.
  Variable items : list Id.
  Hypothesis Hitems : contents (arrays model) ListPayload w x = Some items.
  Local Notation i := (pop_index (length items) n).
  Local Notation read := (read_at model x i).
  Local Notation remove := (remove_at model release x i).
  Local Notation run := (update_run mapped_method n n x w).
  Local Notation result := (identify_result identify).

  Theorem mapped_trace steps out after :
    run steps (result_status out) ((after,result_channel out),pending_error out) <->
    ∃ original, out = result after original ∧ update_trace read remove w steps original after.
  Proof.
    rewrite update_run_exact /= identify_trace.
    split; intros (original & -> & Hrun); exists original; split; try done;
      by apply (selected_trace model release x n w items Hitems).
  Qed.

  Theorem mapped_execution out after :
    pop_effect model release x i w out after ->
    let mapped := result after out in
    ∃ steps, run steps (result_status mapped) ((after,result_channel mapped),pending_error mapped).
  Proof.
    rewrite /pop_effect update_erase. intros (steps & Hrun).
    exists steps. apply mapped_trace. by exists out.
  Qed.

  (* With a faithful interpretation we can also recover the exact
     foreign error handle from a method execution. *)
  Theorem mapped_pop_exact out after :
    (∀ e e', identify after e = identify after e' -> e = e') ->
    let mapped := result after out in
    pop_effect model release x i w out after <->
    ∃ steps, run steps (result_status mapped) ((after,result_channel mapped),pending_error mapped).
  Proof.
    intros Hinj mapped. split; first by apply mapped_execution.
    intros (steps & Hrun). apply mapped_trace in Hrun as (original & Heq & Hrun).
    have -> : out = original by eapply identify_result_inj; [exact Hinj|exact Heq].
    apply update_erase. by exists steps.
  Qed.
End Mapped.
