From Stdlib Require Import ZArith List Bool Lia.
From SnakeEyes.Runtime Require Import Text Result Effects.
Import ListNotations.
Local Open Scope Z_scope.

(* In the pinned interpreter, the configurable Python limit and the
   ordinary C-entry budget are independent. Depth counts Python frames. *)
Record call_state (W : Type) := CallState {
  py_limit : Z;
  py_depth : nat;
  c_left : Z;
  call_data : W
}.
Arguments CallState {W} _ _ _ _.
Arguments py_limit {W} _.
Arguments py_depth {W} _.
Arguments c_left {W} _.
Arguments call_data {W} _.

Definition location_string (bytes : text) :=
  exists chars, valid_text chars /\ existsb surrogate chars = false /\
    bytes = flat_map utf8_char chars.

Section Calls.
  Context {W E : Type}.
  Variable overflow : text -> W -> E -> W -> Prop.
  Implicit Types s : call_state W.

  Definition py_left s := py_limit s - Z.of_nat (py_depth s).
  Definition set_limit n s := CallState n (py_depth s) (c_left s) (call_data s).
  Definition shift_c d s := CallState (py_limit s) (py_depth s) (c_left s + d) (call_data s).

  Lemma set_limit_preserves_depth n s :
    n - py_left (set_limit n s) = Z.of_nat (py_depth s) /\
    c_left (set_limit n s) = c_left s.
  Proof. unfold py_left, set_limit. simpl. split; [lia|reflexivity]. Qed.

  (* Ordinary GIL path, with USE_STACKCHECK off and no overflow headroom.
     The inline check tests the old count before decrementing it. *)
  Definition enter_call (location : text) : effect (call_state W) unit E :=
    fun s out after =>
      if c_left s <? 0 then
        exists e w, overflow location (call_data s) e w /\ out = Raised e /\
          after = CallState (py_limit s) (py_depth s) (c_left s) w
      else out = Returned tt /\ after = shift_c (-1) s.

  Definition leave_call := shift_c 1.

  Definition call_guard location s out after :=
    exists mid, enter_call location s out mid /\
      after = match out with Returned _ => leave_call mid | Raised _ => mid end.

  Lemma entered location s mid :
    enter_call location s (Returned tt) mid ->
    0 <= c_left s /\ c_left mid = c_left s - 1 /\ leave_call mid = s.
  Proof.
    unfold enter_call. destruct (c_left s <? 0) eqn:H.
    - intros (e & w & _ & Hbad & _). discriminate.
    - intros [_ ->]. apply Z.ltb_ge in H. destruct s. simpl in *.
      unfold leave_call, shift_c. simpl. repeat split; try lia. f_equal. lia.
  Qed.

  Lemma guard_with_room location s out after :
    0 <= c_left s -> call_guard location s out after -> out = Returned tt /\ after = s.
  Proof.
    intros H [mid [Hentry Hafter]].
    pose proof Hentry as Hcopy. unfold enter_call in Hcopy.
    rewrite (proj2 (Z.ltb_ge _ _) H) in Hcopy. destruct Hcopy as [-> _].
    destruct (entered _ _ _ Hentry) as [_ [_ Hleave]]. rewrite Hafter. auto.
  Qed.

  Lemma guard_exhausted location s out after :
    c_left s < 0 -> call_guard location s out after ->
    exists e, out = Raised e /\ c_left after = c_left s /\
      overflow location (call_data s) e (call_data after).
  Proof.
    intros H [mid [Hentry Hafter]]. unfold enter_call in Hentry.
    rewrite (proj2 (Z.ltb_lt _ _) H) in Hentry.
    destruct Hentry as (e & w & Hfail & -> & ->). subst after. exists e. auto.
  Qed.
End Calls.

(* Distinguish a recorded entry from the early return when the thread
   dictionary cannot be obtained. Both return zero and require Leave.
   The active list stores identities in most-recent-first order. *)
Inductive repr_entry := AlreadyRendering | BeginRendering (recorded : bool).

Record repr_state (W O : Type) := ReprState {
  active : list O;
  repr_data : W
}.
Arguments ReprState {W O} _ _.
Arguments active {W O} _.
Arguments repr_data {W O} _.

Record repr_ops (W O E : Type) := {
  identity_decision : forall a b : O, {a = b} + {a <> b};
  reserve : O -> effect W bool E;
  (* Removal can fail silently. The pending exception is restored even
     when removal fails. This action includes release of any list root. *)
  forget : O -> bool -> W -> bool -> W -> Prop
}.
Arguments identity_decision {W O E} _ _ _.
Arguments reserve {W O E} _ _ _ _ _.
Arguments forget {W O E} _ _ _ _ _ _.

Section Representation.
  Context {W O E : Type}.
  Variable ops : repr_ops W O E.
  Implicit Types s : repr_state W O.

  Definition repr_enter x : effect (repr_state W O) repr_entry E :=
    fun s out after =>
      if in_dec (identity_decision ops) x (active s)
      then out = Returned AlreadyRendering /\ after = s
      else exists attempt w, reserve ops x (repr_data s) attempt w /\
        match attempt with
        | Raised e => out = Raised e /\ after = ReprState (active s) w
        | Returned true => out = Returned (BeginRendering true) /\
                           after = ReprState (x :: active s) w
        | Returned false => active s = [] /\ out = Returned (BeginRendering false) /\
                            after = ReprState [] w
        end.

  (* The client discipline is nested. Keep the private list well formed
     and free of keys with user-defined equality. *)
  Definition can_leave x (recorded : bool) s :=
    if recorded then exists rest, active s = x :: rest else active s = [].

  Definition repr_leave x recorded s after :=
    exists removed w, forget ops x recorded (repr_data s) removed w /\
      after = ReprState (if recorded && removed then tl (active s) else active s) w.

  Definition repr_guard x s out after :=
    exists mid, repr_enter x s out mid /\
      match out with
      | Returned (BeginRendering b) => repr_leave x b mid after
      | _ => after = mid
      end.

  Lemma begin_can_leave x recorded s mid :
    repr_enter x s (Returned (BeginRendering recorded)) mid -> can_leave x recorded mid.
  Proof.
    unfold repr_enter, can_leave. destruct (in_dec _ _ _).
    - intros [H _]. discriminate.
    - intros ([[|]|e] & w & _ & H).
      + destruct H as [H ->]. injection H as ->. exists (active s). reflexivity.
      + destruct H as [_ [H ->]]. injection H as ->. reflexivity.
      + destruct H as [H _]. discriminate.
  Qed.

  Lemma repr_active x s out after :
    In x (active s) -> repr_enter x s out after -> out = Returned AlreadyRendering /\ after = s.
  Proof. unfold repr_enter. destruct (in_dec _ _ _); tauto. Qed.

  Lemma second_entry x s mid out after :
    repr_enter x s (Returned (BeginRendering true)) mid ->
    repr_enter x mid out after -> out = Returned AlreadyRendering /\ after = mid.
  Proof.
    intros H. apply repr_active. destruct (begin_can_leave _ _ _ _ H) as [rest ->]. now left.
  Qed.

  Lemma repr_balanced x s out after :
    (forall w w', ~ forget ops x true w false w') ->
    repr_guard x s out after -> active after = active s.
  Proof.
    intros Hclean [mid [Henter Hfinish]]. unfold repr_enter in Henter.
    destruct (in_dec _ _ _).
    - destruct Henter as [-> ->]. simpl in Hfinish. now subst after.
    - destruct Henter as ([[|]|e] & w & _ & H).
      + destruct H as [-> ->]. destruct Hfinish as (removed & w' & Hdone & ->).
        destruct removed; [reflexivity|exfalso; exact (Hclean w w' Hdone)].
      + destruct H as [Hempty [-> ->]]. destruct Hfinish as (removed & w' & _ & ->).
        now rewrite Hempty.
      + destruct H as [-> ->]. simpl in Hfinish. now subst after.
  Qed.
End Representation.
