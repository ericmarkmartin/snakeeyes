From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.CAPI Require Import NativeMachine NativeRuns.
From SnakeEyes.CPython Require Import VectorCallCode NoArgsSteps.

(* Nullary vector calls on the mixed stack. The dispatcher itself
   runs as generated C. Its imports include lookup of the callable's
   current slot and two distinct ways of requesting a Python call. *)
Record vector_sites := VectorSites {
  public_sites : noargs_sites;
  lookup_at : addr;
  mask_at : addr;
  fallback_at : addr;
  check_at : addr;
  occurred_at : addr;
  exception_class : loc;
  different_reads : lookup_at ≠ occurred_at
}.

Definition dispatch_body c :=
  impl__PyObject_VectorcallTstate (fn_loc (fallback_at c)) (fn_loc (lookup_at c))
    (fn_loc (mask_at c)) (fn_loc (check_at c)).
Definition dispatch_thread c := thread_ptr (public_sites c).
Definition selected_slot (a : option addr) := default NULL_loc (fn_loc <$> a).
Definition fast_values p :=
  [val_of_loc p; val_of_loc NULL_loc; i2v 0 u64; val_of_loc NULL_loc].
Definition slow_values c p :=
  [val_of_loc (dispatch_thread c); val_of_loc p; val_of_loc NULL_loc; i2v 0 i64;
    val_of_loc NULL_loc].
Definition check_values c p v :=
  [val_of_loc (dispatch_thread c); val_of_loc p; v; val_of_loc NULL_loc].

(* This profile has one exception class. Reading the indicator
   reports its type, never the exception value itself. The original
   exception identity remains on the mixed stack. *)
Definition current_type {Id} c (err : option Id) :=
  match err with None => NULL_loc | Some _ => exception_class c end.

Section Imports.
  Context {W Id : Type}.
  Variable ptr : pointers Id.
  Variable c : vector_sites.
  Variable lookup_slot : W -> Id -> option addr.
  Local Notation object x := (address_of ptr x).

  Inductive vector_service : addr -> list val -> W -> option Id -> service Id -> W -> Prop :=
  | CurrentThread w :
      vector_service (get_at (public_sites c)) [] w None
        (Immediate (val_of_loc (dispatch_thread c)) None) w
  | LookupSlot w x :
      vector_service (lookup_at c) [object_value ptr x] w None
        (Immediate (val_of_loc (selected_slot (lookup_slot w x))) None) w
  | MaskEmpty w :
      vector_service (mask_at c) [i2v 0 u64] w None (Immediate (i2v 0 i64) None) w
  | FastCall w x a :
      lookup_slot w x = Some a ->
      vector_service a (fast_values (object x)) w None (Invoke x []) w
  | SlowCall w x :
      lookup_slot w x = None ->
      vector_service (fallback_at c) (slow_values c (object x)) w None (Invoke x []) w
  | ReadIndicator w err :
      vector_service (occurred_at c) [val_of_loc (dispatch_thread c)] w err
        (Immediate (val_of_loc (current_type c err)) err) w
  | CheckReply w x r :
      vector_service (check_at c) (check_values c (object x) (exit_value ptr r))
        w (pending r) (Immediate (exit_value ptr r) (pending r)) w.

  Lemma current_effect w :
    serves vector_service (get_at (public_sites c)) [] w None
      (Immediate (val_of_loc (dispatch_thread c)) None) w.
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. by inversion H.
  Qed.

  Lemma lookup_effect w x :
    serves vector_service (lookup_at c) [object_value ptr x] w None
      (Immediate (val_of_loc (selected_slot (lookup_slot w x))) None) w.
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. have Hsep := different_reads c. inversion H; subst; try congruence.
    match goal with Heq : address_of ptr _ = address_of ptr _ |- _ =>
      by apply (different_objects ptr) in Heq; subst end.
  Qed.

  Lemma occurred_effect w err :
    serves vector_service (occurred_at c) [val_of_loc (dispatch_thread c)] w err
      (Immediate (val_of_loc (current_type c err)) err) w.
  Proof.
    intros s u. split; last by intros [-> ->]; apply ReadIndicator.
    intros H. have Hsep := different_reads c. inversion H; subst; [congruence|done].
  Qed.

  Lemma mask_effect w :
    serves vector_service (mask_at c) [i2v 0 u64] w None (Immediate (i2v 0 i64) None) w.
  Proof.
    intros s u. split; last by intros [-> ->]; constructor.
    intros H. by inversion H.
  Qed.

  Lemma fast_effect w x a :
    lookup_slot w x = Some a -> a ≠ check_at c ->
    serves vector_service a (fast_values (object x)) w None (Invoke x []) w.
  Proof.
    intros Hlookup Hne s u. split; last by intros [-> ->]; apply FastCall.
    intros H. inversion H; subst; try congruence.
    match goal with Heq : address_of ptr _ = address_of ptr _ |- _ =>
      by apply (different_objects ptr) in Heq; subst end.
  Qed.

  Lemma slow_effect w x :
    lookup_slot w x = None ->
    serves vector_service (fallback_at c) (slow_values c (object x)) w None (Invoke x []) w.
  Proof.
    intros Hlookup s u. split; last by intros [-> ->]; apply SlowCall.
    intros H. inversion H; subst.
    match goal with Heq : address_of ptr _ = address_of ptr _ |- _ =>
      by apply (different_objects ptr) in Heq; subst end.
  Qed.

  (* Check the actual result and indicator in the world the callback
     produced. There is no second lookup of the callable's slot. *)
  Lemma checked_effect w x r :
    (∀ y, lookup_slot w y ≠ Some (check_at c)) ->
    serves vector_service (check_at c) (check_values c (object x) (exit_value ptr r))
      w (pending r) (Immediate (exit_value ptr r) (pending r)) w.
  Proof.
    intros Hsep s u. split; last by intros [-> ->]; apply CheckReply.
    intros H. inversion H; subst.
    - exfalso. by eapply Hsep.
    - by simplify_eq.
  Qed.
End Imports.
