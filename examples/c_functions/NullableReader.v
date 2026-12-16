From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases ForcedSteps.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeActions.

From SnakeEyes.Examples.CFunctions Require Export HelperMachine.

(* The raw C helper returns a nullable pointer. Only the adapter
   above it can turn an empty result into an owned Python object. *)
Definition nullable_term (Id : Type) := helper_term (option Id).
Definition Reading {Id} (e : runtime_expr) : nullable_term Id := InHelper e.
Definition ReadResult {Id} (v : option Id) := HelperResult v.

Section Reader.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable api : addr.
  Variable inspect : W -> option Id.
  Variable arguments : list val.

  Definition optional_value (result : option Id) : val :=
    match result with Some x => object_value ptr x | None => val_of_loc NULL_loc end.

  Lemma optional_value_inj a b : optional_value a = optional_value b -> a = b.
  Proof.
    destruct a as [x|], b as [y|]; last done;
      cbn [optional_value object_value]; intros H; apply (inj val_of_loc) in H.
    - by apply (different_objects ptr) in H; subst.
    - by apply (object_non_null ptr) in H.
    - by symmetry in H; apply (object_non_null ptr) in H.
  Qed.

  Definition reader_import := helper_import (Id:=Id) api optional_value inspect id arguments.
  Definition read_step := helper_step ptr api optional_value inspect id arguments.
  Definition read_value := @helper_value (option Id).
  Definition read_laws := helper_laws ptr api optional_value inspect id arguments.
  Definition read_machine := Sequential ReadResult read_value read_step read_laws.

  Lemma reader_internal e σ q τ w err next after :
    c_step e σ q τ ->
    read_step (Reading e) ((w,σ),err) next after <->
      ∃ u t, c_step e σ u t ∧ next = Reading u ∧ after = ((w,t),err).
  Proof. apply helper_internal. Qed.

  Lemma reader_service K w σ err :
    σ.(st_fntbl) !! api = None ->
    unique_step read_step (Reading (plug K (invoke_c api arguments))) ((w,σ),err)
      (Reading (plug K (of_val (optional_value (inspect w))))) ((w,σ),err).
  Proof. exact (helper_service ptr api optional_value inspect id arguments K w σ err). Qed.

  Lemma reader_result x σ :
    unique_step read_step (Reading (of_val (optional_value x))) σ (ReadResult x) σ.
  Proof. by apply helper_result, optional_value_inj. Qed.
End Reader.
