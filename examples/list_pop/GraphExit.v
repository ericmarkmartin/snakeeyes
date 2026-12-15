From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences ReturnObject ReturnSafety ReturnUpdate
  ReturnSequences ListPop RelativeIndex RelativePop Named Lowering Correspondence NamedUpdate NamedTrace.

Local Open Scope string_scope.

(* An observation of a program already verified by semantic typing.
   These ghost resources are allocated inside adequacy. The C caller
   keeps its own ownership proof. *)
Section Exit.
  Context `{Countable Id}.
  Local Notation world := (sequence_state Id).
  Local Definition proofΣ : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ (machine_state world Id);
      ghost_varΣ (machine_state (result_world world Id) Id)].

  Variable limit : Z.
  Variable fault : Id.
  Variable fail : bool.
  Variable slot : length_slot.
  Variable h : object_heap Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (List.length items) n).
  Local Notation start := (sequence_start_with slot h x header ListPayload items).
  Local Notation m := (relative_model limit fault fail).
  Local Notation finish := (update_exit_with x header items (without_item items i)
    (pop_outcome fault fail items i) slot).

  Definition observed_pop out after :=
    heap_closed (objects after) ∧ live (objects after) (exit_identity out) ∧ finish after out.

  Lemma observe_graph_exit steps out after :
    heap_closed h -> object_at h x (sequence_record header (Published ListPayload items)) ->
    live h fault ->
    update_run m n n x start steps (result_status out)
      ((after,result_channel out),pending_error out) ->
    observed_pop out after.
  Proof.
    intros Hclosed Hx Hfault Htrace.
    have Hsafe : adequate (Λ := named_machine (Name := string) (return_model m)) NotStuck
        (NamedFrame [("xs",x)] [] (named_update "xs" "picked" n n)) ((start,None),None)
        (object_exit objects finish).
    { eapply lift_lowered with (c := relative_pop n); first by apply lower_named_update.
      by apply (relative_pop_safety limit fault fail x header items n proofΣ h slot). }
    have Hex := adequate_result _ _ _ _ Hsafe [] ((after,result_channel out),pending_error out)
      (result_status out) (ltac:(apply language.erased_steps_nsteps; by exists steps, [])).
    destruct Hex as (r & Hdecoded & _ & Hgraph).
    have Hdecode := proj2 (decode_object_exact (result_channel out) (result_status out) out)
      (conj eq_refl eq_refl).
    change (decode_object (result_channel out) (result_status out) = Some r) in Hdecoded.
    rewrite Hdecode in Hdecoded. by injection Hdecoded as <-.
  Qed.
End Exit.
