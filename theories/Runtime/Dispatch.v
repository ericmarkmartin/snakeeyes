From SnakeEyes.Runtime Require Import Result.

(* A single effective slot with an operation-specific missing-method error.
   The invocation includes any nested calls and protocol conversion. *)
Section Dispatch.
  Context {World Object Slot Value Exception : Type}.
  Variable lookup : World -> Object -> option Slot.
  Variable missing : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World -> api_result Value Exception -> World -> Prop.

  Inductive slot_call (o : Object) (w : World) : api_result Value Exception -> World -> Prop :=
  | Missing e after : lookup w o = None -> missing o w e after ->
      slot_call o w (Raised e) after
  | Dispatch s out after : lookup w o = Some s -> invoke s o w out after ->
      slot_call o w out after.

  Lemma known_slot o w s out after :
    lookup w o = Some s -> slot_call o w out after -> invoke s o w out after.
  Proof.
    intros Hslot Hcall. destruct Hcall as [e final Hnone _|t result final Ht Hi].
    - congruence.
    - assert (t = s) by congruence. subst t. exact Hi.
  Qed.

  Lemma missing_slot o w out after :
    lookup w o = None -> slot_call o w out after ->
    exists e, out = Raised e /\ missing o w e after.
  Proof. intros Hslot Hcall. destruct Hcall; [eauto | congruence]. Qed.
End Dispatch.

Arguments known_slot {World Object Slot Value Exception lookup missing invoke o w s out after} _ _.
Arguments missing_slot {World Object Slot Value Exception lookup missing invoke o w out after} _ _.
