From Stdlib Require Import ssreflect PeanoNat.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects Lookup Attributes AttributeHook
  Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import ParticipantSum DescriptorPlan FallbackControl FallbackHooks
  FallbackContract GetterHeap GetterPath HookStackGraph HookStackModel HookStackProgram HookStackPath.

Section Entry.
  Variable accept : bool.
  Local Notation p := (hooked_stack accept).
  Local Notation calls := (hooked_calls accept).
  Local Notation base := (hooked_base_api accept calls).
  Local Notation matches := (catches_hook accept).
  Local Notation host := (hooked_host accept).
  Local Notation root := (python_member hook_dispatch host hooked_native).
  Definition read_frame_slot := caller_slot hooked_api via_descriptor via_hooks matches clear_hook.
  Definition backup_frame_slot := backup_member hooked_api via_descriptor via_hooks matches clear_hook.
  Definition direct_slot := plain_slot hooked_api via_descriptor via_hooks matches clear_hook.
  Definition routed_slot := hook_slot hooked_api via_descriptor via_hooks matches clear_hook.
  Definition public_lookup := get (hooked_model accept calls) Attribute.

  Lemma known_receiver : known_hook hooked_attrs 26 base routed_subject p
      (nested_member routed_slot root) 3.
  Proof.
    intros x n w Hx. unfold routed_subject in Hx. apply Nat.eqb_eq in Hx as ->.
    split; first done. split; first by exists shadow_record.
    exists 26. split; first done. intros. by exists shadow_record.
  Qed.

  Lemma plain_lookup x n w r t :
    calls 26 [x;n] w r t <-> get base Attribute x n w r t.
  Proof.
    apply (descriptor_entry hooked_attrs 31 15 p (nested_member direct_slot root) 26 x n w r t).
    done.
  Qed.

  (* The stack itself chooses the protocol by receiver. Both branches
     accept an object-valued name, including aliases of the receiver. *)
  Theorem service_lookup x n w r t :
    calls 3 [x;n] w r t <-> public_lookup x n w r t.
  Proof.
    unfold public_lookup, hooked_model. cbn [get hook_lookups].
    destruct (routed_subject w x) eqn:Hx.
    - exact (installed_call hooked_attrs 26 base routed_subject p
        (nested_member routed_slot root) 3 known_receiver x n w r t Hx).
    - apply (descriptor_entry hooked_attrs 31 15 p (nested_member direct_slot root) 3 x n w r t).
      change (PythonFrame (Native:=callback) (select_read_key w [x;n]) = PythonFrame plain_key).
      by cbn [select_read_key]; rewrite Hx.
  Qed.

  Corollary variable_lookup x n w r t :
    calls 22 [x;n] w r t <-> public_lookup x n w r t.
  Proof.
    eapply iff_trans; first exact (variable_through hook_dispatch hooked_api host
      read_frame_slot hooked_native x n w eq_refl r t).
    apply service_lookup.
  Qed.

  Corollary literal_lookup x w r t :
    calls 10 [x] w r t <-> public_lookup x 6 w r t.
  Proof.
    eapply iff_trans; first exact (read_through hook_dispatch hooked_api host
      read_frame_slot hooked_native x w eq_refl r t).
    apply service_lookup.
  Qed.

  Corollary variable_literal x w r t :
    calls 22 [x;6] w r t <-> calls 10 [x] w r t.
  Proof. by rewrite variable_lookup literal_lookup. Qed.
End Entry.
