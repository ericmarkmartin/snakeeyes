From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects OnError Ssize Integer.
Import ListNotations.
Local Open Scope Z_scope.

(* Look up struct.calcsize at call time. An application can replace the
   module or function, and the result can be any Python object. *)
Record format_model (W O E : Type) := FormatModel {
  lookup_calcsize : effect W O E;
  decode_format : list Z -> effect W O E;
  call_calcsize : O -> O -> effect W O E;
  integer_payload : W -> O -> option Z;
  conversion_failure : conversion_error -> W -> E -> W -> Prop;
  drop_temporary : O -> option E -> W -> W -> Prop
}.
Arguments lookup_calcsize {W O E} _.
Arguments decode_format {W O E} _.
Arguments call_calcsize {W O E} _.
Arguments integer_payload {W O E} _.
Arguments conversion_failure {W O E} _.
Arguments drop_temporary {W O E} _.

Section Format.
  Context {W O E : Type}.
  Variable m : format_model W O E.
  Variable limit : Z.
  Local Notation drop := (release_all (drop_temporary m)).

  Definition to_size (r : O) : effect W (py_ssize_t limit) E :=
    fun w => match as_ssize limit (integer_payload m w r) with
             | Returned v => succeed v w
             | Raised code => reject (conversion_failure m code) w
             end.

  Definition format_size (fmt : list Z) : effect W (py_ssize_t limit) E :=
    chain (lookup_calcsize m) (fun f =>
    chain (on_error drop [f] (decode_format m fmt)) (fun s =>
    chain (on_error drop [f;s] (call_calcsize m f s)) (fun r =>
    cleanup drop [f;s;r] (to_size r)))).

  Lemma format_success fmt w value after :
    format_size fmt w (Returned value) after <->
    exists f u s v r t, lookup_calcsize m w (Returned f) u /\
      decode_format m fmt u (Returned s) v /\ call_calcsize m f s v (Returned r) t /\
      as_ssize limit (integer_payload m t r) = Returned value /\
      drop [f;s;r] None t after.
  Proof.
    unfold format_size. split.
    - rewrite chain_returned. intros [f [u [Hf H]]].
      rewrite chain_returned in H. destruct H as [s [v [Hs H]]].
      rewrite chain_returned in H. destruct H as [r [t [Hr [k [Hconv Hdrop]]]]].
      exists f,u,s,v,r,t. split; [assumption|]. split; [exact Hs|]. split; [exact Hr|].
      unfold to_size in Hconv. destruct (as_ssize limit (integer_payload m t r)).
      + destruct Hconv as [He ->]. injection He as ->. split; [reflexivity|exact Hdrop].
      + destruct Hconv as [? [He _]]. discriminate.
    - intros (f & u & s & v & r & t & Hf & Hs & Hr & Hval & Hdrop).
      apply chain_returned. exists f, u. split; [exact Hf|].
      apply chain_returned. exists s, v. split; [exact Hs|].
      apply chain_returned. exists r, t. split; [exact Hr|].
      exists t. unfold to_size. rewrite Hval. split; [split; reflexivity|exact Hdrop].
  Qed.

  Lemma format_call_failed fmt f s w u v t e after :
    lookup_calcsize m w (Returned f) u -> decode_format m fmt u (Returned s) v ->
    call_calcsize m f s v (Raised e) t -> drop [f;s] (Some e) t after ->
    format_size fmt w (Raised e) after.
  Proof.
    intros Hf Hs Hcall Hdrop. apply chain_raised. right. exists f,u. split; [exact Hf|].
    apply chain_raised. right. exists s,v. split; [exact Hs|].
    apply chain_raised. left. exists t. auto.
  Qed.

  Lemma format_negative_one fmt f s r w u v t after :
    0 <= limit ->
    lookup_calcsize m w (Returned f) u -> decode_format m fmt u (Returned s) v ->
    call_calcsize m f s v (Returned r) t -> integer_payload m t r = Some (-1) ->
    drop [f;s;r] None t after ->
    exists out, format_size fmt w out after /\
      encode_result ssize_value (-1) out = (-1, None).
  Proof.
    intros Hlimit Hf Hs Hr Hpayload Hdrop.
    destruct (as_ssize_fits limit (-1) ltac:(lia)) as [n [Hn Hv]].
    exists (Returned n). split; [|simpl; now rewrite Hv].
    apply format_success. exists f,u,s,v,r,t. rewrite Hpayload. tauto.
  Qed.
End Format.
