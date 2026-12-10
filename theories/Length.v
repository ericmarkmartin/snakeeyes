From Coq Require Import ZArith.
Open Scope Z_scope.

(* The caller enters with a live receiver and a clear exception indicator.
   World includes all other observable state, including aliased objects. *)
Section Length.
  Context {World Object Slot Exception : Type}.
  Variable ssize_max : Z.
  Variable lookup : World -> Object -> option Slot.
  Variable missing_error : Object -> World -> Exception -> World -> Prop.

  Inductive outcome :=
  | Length (n : Z) (in_range : 0 <= n <= ssize_max)
  | Raised (err : Exception).

  (* A completing invocation includes all nested calls made by the handler.
     The outcome describes the result after length-protocol conversion. *)
  Variable invoke : Slot -> Object -> World -> outcome -> World -> Prop.

  Inductive size_call (p : Object) (w : World)
      : Z -> option Exception -> World -> Prop :=
  | Missing e w' : lookup w p = None -> missing_error p w e w' ->
      size_call p w (-1) (Some e) w'
  | Success s n bound w' : lookup w p = Some s ->
      invoke s p w (Length n bound) w' ->
      size_call p w n None w'
  | Failure s e w' : lookup w p = Some s ->
      invoke s p w (Raised e) w' ->
      size_call p w (-1) (Some e) w'.

  Theorem size_result p w r err w' :
    size_call p w r err w' ->
    (0 <= r <= ssize_max /\ err = None) \/
    (r = -1 /\ exists e, err = Some e).
  Proof. intros H. destruct H; eauto. Qed.

  (* A known handler can strengthen both the result and the effect on World. *)
  Theorem size_known_seven p w s r err w' :
    lookup w p = Some s ->
    (forall out after, invoke s p w out after ->
       (exists bound, out = Length 7 bound) /\ after = w) ->
    size_call p w r err w' ->
    r = 7 /\ err = None /\ w' = w.
  Proof.
    intros Hslot Hhandler Hcall. destruct Hcall as [e v Hnone Herror|t n b v Ht Hi|t e v Ht Hi].
    - congruence.
    - assert (t = s) by congruence. subst t.
      destruct (Hhandler _ _ Hi) as [[bound Heq] ->].
      inversion Heq. auto.
    - assert (t = s) by congruence. subst t.
      destruct (Hhandler _ _ Hi) as [[bound Heq] _]. discriminate.
  Qed.
End Length.
