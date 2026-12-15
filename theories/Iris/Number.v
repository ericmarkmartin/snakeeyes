From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dispatch Number.
From SnakeEyes.Iris Require Import Contract.

Section Number.
  Context {Σ : gFunctors} {W O H Slot E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable lookup : unary_number -> W -> O -> option Slot.
  Variable unsupported : unary_number -> O -> W -> E -> W -> Prop.
  Variable invoke : Slot -> O -> W -> api_result O E -> W -> Prop.

  (* ObjectCall.owned_binding instantiates this specification for an
     entry point which transfers ownership of its result. *)
  Definition generic_number_spec op (entry : binding Σ H (api_result O E)) : iProp Σ :=
    unary_spec runtime receiver (slot_call (lookup op) (unsupported op) invoke) entry.

  Lemma run_integer_unary (payload : W -> O -> option Z) op entry p o w s n :
    lookup op w o = Some s ->
    payload w o = Some n ->
    (forall result after x, payload w o = Some x ->
       invoke s o w (Returned result) after -> payload after result = Some (integer_unary op x)) ->
    generic_number_spec op entry -∗ receiver p o -∗ runtime w None -∗
    run entry p (λ out, receiver p o ∗ ∃ after,
       ⌜match out with
        | Returned result => payload after result = Some (integer_unary op n)
        | Raised _ => True end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hs Hn Hhandler) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw". iFrame "Hp". iExists after. iFrame.
    iPureIntro. destruct out; last done. eapply Hhandler; first exact Hn.
    eapply known_slot; eassumption.
  Qed.
End Number.

Section Hash.
  Context {Σ : gFunctors} {W O H Slot E : Type}.
  Variable maximum : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable lookup : W -> O -> option Slot.
  Variable unhashable : O -> W -> E -> W -> Prop.
  Local Notation result := (api_result (hash_value maximum) E).
  Variable invoke : Slot -> O -> W -> result -> W -> Prop.

  Definition generic_hash_spec (entry : binding Σ H result) : iProp Σ :=
    unary_spec runtime receiver (slot_call lookup unhashable invoke) entry.

  (* A missing hash slot has the same observable effect as the explicit
     unhashable handler. In particular, raising may change the world. *)
  Lemma run_missing_hash entry p o w :
    lookup w o = None ->
    generic_hash_spec entry -∗ receiver p o -∗ runtime w None -∗
    run entry p (unary_post runtime receiver (missing_action unhashable) p o w).
  Proof.
    iIntros (Hnone) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hcall) "Hp Hw". iExists after. iFrame.
    iPureIntro. exact (missing_slot Hnone Hcall).
  Qed.
End Hash.
