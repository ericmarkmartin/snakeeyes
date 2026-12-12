From Stdlib Require Import ZArith Lia.
From SnakeEyes.Runtime Require Import Result Ssize.
From SnakeEyes.Runtime Require Export Dispatch.
Local Open Scope Z_scope.

Record length_value (ssize_max : Z) := {
  length_ssize : py_ssize_t ssize_max;
  length_nonnegative : 0 <= ssize_value length_ssize
}.

Arguments length_ssize {ssize_max} _.
Definition length_Z {m} (n : length_value m) := ssize_value (length_ssize n).

Definition make_length {m} (n : Z) (bound : 0 <= n <= m) : length_value m.
Proof.
  assert (fits : -(m + 1) <= n <= m) by lia.
  exact {| length_ssize := {| ssize_value := n; ssize_range := fits |};
           length_nonnegative := proj1 bound |}.
Defined.

(* The caller enters with a live receiver and a clear exception indicator.
   World includes all other observable state, including aliased objects. *)
Section Length.
  Context {World Object Slot Exception : Type}.
  Variable ssize_max : Z.
  Variable lookup : World -> Object -> option Slot.
  Variable missing_error : Object -> World -> Exception -> World -> Prop.

  Local Notation result := (api_result (length_value ssize_max) Exception).

  (* Invocation includes nested calls and length-protocol conversion. *)
  Variable invoke : Slot -> Object -> World -> result -> World -> Prop.

  Definition length_call := slot_call lookup missing_error invoke.

  Definition size_call p w r err after :=
    exists out, length_call p w out after /\ encode_result length_Z (-1) out = (r, err).

  Theorem size_result p w r err after :
    size_call p w r err after ->
    (0 <= r <= ssize_max /\ err = None) \/
    (r = -1 /\ exists e, err = Some e).
  Proof.
    intros [[n|e] [_ Heq]]; inversion Heq; subst.
    - left. split; [|reflexivity].
      destruct n as [v Hn]. unfold length_Z; simpl. pose proof (ssize_range v). lia.
    - right. eauto.
  Qed.

  Theorem size_known_length p w s (n : length_value ssize_max) r err after :
    lookup w p = Some s ->
    (forall out final, invoke s p w out final -> out = Returned n /\ final = w) ->
    size_call p w r err after ->
    r = length_Z n /\ err = None /\ after = w.
  Proof.
    intros Hslot Hhandler [out [Hcall Heq]].
    pose proof (known_slot Hslot Hcall) as Hi.
    destruct (Hhandler _ _ Hi) as [-> ->]. inversion Heq. auto.
  Qed.
End Length.

(* Size prefers sq_length. Each protocol-specific entry point considers only its own slot. *)
Inductive length_protocol := ObjectSize | SequenceSize | MappingSize.

Definition select_length {S} (protocol : length_protocol)
    (sequence mapping : option S) : option S :=
  match protocol with
  | SequenceSize => sequence
  | MappingSize => mapping
  | ObjectSize => match sequence with Some s => Some s | None => mapping end
  end.
