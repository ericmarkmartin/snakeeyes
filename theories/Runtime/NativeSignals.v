From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.

(* POSIX signal dispositions are independent of Python's signal table.
   A native address observed in an old action is opaque. The flags may
   even have selected the three-argument handler convention. *)
Inductive native_handler (H : Type) :=
| DefaultAction
| IgnoreAction
| HandlerAddress (address : H).
Arguments DefaultAction {H}.
Arguments IgnoreAction {H}.
Arguments HandlerAddress {H} _.

Record action_flags := ActionFlags {
  extra_mask : gset Z;
  on_altstack : bool;
  restart_calls : bool;
  extended_info : bool
}.
Definition python_flags := ActionFlags ∅ true false false.

Record signal_action (H : Type) := SignalAction {
  disposition : native_handler H;
  flags : action_flags
}.
Arguments SignalAction {H} _ _.
Arguments disposition {H} _.
Arguments flags {H} _.

(* None represents an invalid or unreadable signal number. The model
   uses stable queryability while the caller owns the signal slot. *)
Section Dispositions.
  Context {H : Type}.
  Variable can_set : Z -> native_handler H -> bool -> Prop.
  Implicit Types (n : Z) (slot next : option (signal_action H))
    (h : native_handler H) (old : signal_action H) (out : option (native_handler H)).

  Definition read_handler slot := disposition <$> slot.
  Definition installed h := SignalAction h python_flags.

  Definition replace_handler n slot h out next :=
    match slot with
    | None => out = None /\ next = None
    | Some old =>
        (can_set n h true /\ out = Some (disposition old) /\ next = Some (installed h)) \/
        (can_set n h false /\ out = None /\ next = Some old)
    end.

  Lemma failed_install n slot h next :
    replace_handler n slot h None next -> next = slot.
  Proof. destruct slot; simpl; naive_solver. Qed.

  Lemma successful_install n slot h previous next :
    replace_handler n slot h (Some previous) next ->
    read_handler slot = Some previous /\ next = Some (installed h) /\
      read_handler next = Some h.
  Proof.
    destruct slot as [old|]; simpl; last by intros [Heq _].
    intros [[_ [[= ->] ->]]|[_ [Hbad _]]]; done.
  Qed.

  Lemma set_read n old h out next :
    (forall ok, can_set n h ok -> ok = true) ->
    replace_handler n (Some old) h out next ->
    out = Some (disposition old) /\ read_handler next = Some h.
  Proof. intros Hsuccess [[_ [-> ->]]|[Hfail _]]; first done. by specialize (Hsuccess _ Hfail). Qed.

  Lemma restore_action n old h previous mid replaced next :
    replace_handler n (Some old) h (Some previous) mid ->
    replace_handler n mid previous (Some replaced) next ->
    next = Some (SignalAction (disposition old) python_flags) /\ replaced = h.
  Proof.
    intros Hfirst Hsecond.
    destruct (successful_install _ _ _ _ _ Hfirst) as [Hprev _].
    destruct (successful_install _ _ _ _ _ Hsecond) as [Hmid [-> _]].
    have Hseen := proj2 (proj2 (successful_install _ _ _ _ _ Hfirst)).
    change (Some (disposition old) = Some previous) in Hprev.
    injection Hprev as <-. split; first done. congruence.
  Qed.

  Lemma flags_lost n old h previous mid replaced next :
    flags old <> python_flags ->
    replace_handler n (Some old) h (Some previous) mid ->
    replace_handler n mid previous (Some replaced) next ->
    next <> Some old.
  Proof.
    intros Hflags Hfirst Hsecond.
    destruct (restore_action _ _ _ _ _ _ _ Hfirst Hsecond) as [-> _].
    intros [= Heq]. apply Hflags. exact (f_equal flags (eq_sym Heq)).
  Qed.
End Dispositions.
