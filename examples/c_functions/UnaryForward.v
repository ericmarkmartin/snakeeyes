From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Lockstep ForcedSteps.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeStart NativePair
  NativeRead NativeCells NativeReturn.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackInstructions NullaryForward
  NullableReader NullableForward UnarySlot.

Definition forwards_unary (fn : function) api :=
  unary_layout fn ∧ fn.(f_local_vars) = [] ∧
  ∀ l, (unary_frame fn l).(rf_fn).(f_code) !! fn.(f_init) =
    Some (Return (Call (Val (fn_loc api)) [parameter_load l])).

Lemma context_forwards api :
  forwards_unary (impl_client_context (fn_loc api)) api.
Proof.
  split; first done. split; first done. intros l.
  cbn [unary_frame entered_frame rf_fn install subst_function f_code].
  rewrite lookup_fmap. reflexivity.
Qed.

Lemma unary_target fn api l σ :
  forwards_unary fn api ->
  unique_step c_step (entry_code fn [l]) σ
    (plug (call_argument api (returning (unary_frame fn l))) (read_pointer Na1Ord l)) σ.
Proof.
  intros (_ & _ & Hcode). apply c_reduces.
  exact (goto_code (unary_frame fn l) fn.(f_init)
    (Return (Call (Val (fn_loc api)) [parameter_load l])) σ (Hcode l)).
Qed.

Definition unary_end := helper_end.

Section Forward.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable api : addr.
  Variable inspect : W -> option Id.
  Variable x : Id.
  Local Notation receiver := (address_of ptr x).
  Local Notation args := [val_of_loc receiver].
  Local Notation m := (read_machine ptr api inspect args).

  Lemma unary_load K l σ w err :
    has_layout_loc l (ot_layout PtrOp) ->
    stack_bytes l (val_of_loc receiver) 0 σ.(st_heap).(hs_heap) ->
    forced m 2 (Reading (plug K (read_pointer Na1Ord l))) ((w,σ),err)
      (Reading (plug K (of_val (val_of_loc receiver)))) ((w,σ),err).
  Proof.
    apply helper_load.
  Qed.

  (* Entry has selected the address l. The goto, two-step pointer
     load, service call, C return and pointer decoder are forced. *)
  Lemma unary_reduces fn σ l hs w err τ :
    forwards_unary fn api -> σ.(st_fntbl) !! api = None ->
    unary_slot fn receiver σ l hs ->
    released (unary_frame fn l) (entry_state σ hs) τ ->
    forced m 6 (Reading (entry_code fn [l])) ((w,entry_state σ hs),err)
      (ReadResult (inspect w)) ((w,τ),err).
  Proof.
    intros Hbody Hapi Hslot Hfree.
    destruct (unary_access _ _ _ _ _ (proj1 Hbody) Hslot) as (Hl & Hb & _).
    econstructor; first by apply reader_reduces, (unary_target _ _ _ _ Hbody).
    eapply (forced_append _ _ _ _ _ _ 3 _ _
      (unary_load _ _ (entry_state σ hs) _ _ Hl Hb)).
    rewrite argument_value.
    econstructor; first by apply (reader_service ptr api inspect args _ w (entry_state σ hs) _ Hapi).
    econstructor; first by apply reader_reduces, unary_end.
    econstructor; first by apply reader_result. constructor.
  Qed.
End Forward.
