From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import Result.
Import ListNotations.

Inductive weak_kind := WeakRef | Proxy.
Record weak_entry (O : Type) := WeakEntry {
  kind : weak_kind;
  target : option O;
  callback : option O
}.
Arguments WeakEntry {O} _ _ _.
Arguments target {O} _.
Arguments callback {O} _.

Inductive weak_getter := BorrowTarget | AcquireTarget.

Record weak_model (W O E : Type) := {
  py_none : O;
  weakly_referenceable : W -> O -> Prop;
  callable : W -> O -> Prop;
  weak_view : W -> O -> option (weak_entry O);
  get_or_create : weak_kind -> O -> option O -> W -> api_result O E -> W -> Prop;
  invalid_weakref : weak_getter -> O -> W -> E -> W -> Prop
}.
Arguments py_none {W O E} _.
Arguments weakly_referenceable {W O E} _.
Arguments callable {W O E} _.
Arguments weak_view {W O E} _.
Arguments get_or_create {W O E} _.
Arguments invalid_weakref {W O E} _.

Section Weakrefs.
  Context {W O E : Type}.
  Variable model : weak_model W O E.

  Inductive callback_input (w : W) : option O -> option O -> Prop :=
  | NoCallback : callback_input w None None
  | PythonNone : callback_input w (Some (py_none model)) None
  | Notify cb : callable model w cb -> cb <> py_none model -> callback_input w (Some cb) (Some cb).

  (* The strong reference is to the resulting weakref or proxy. The
     runtime may return an existing object for a callback-free request. *)
  Definition make_weak k obj cb w out after :=
    get_or_create model k obj cb w out after /\
    match out with
    | Returned ref => weakly_referenceable model w obj /\
        weak_view model after ref = Some (WeakEntry k (Some obj) cb)
    | Raised _ => True
    end.

  Definition read_weak op ref w (out : api_result (option O) E) after :=
    match weak_view model w ref with
    | Some info => out = Returned (target info) /\ after = w
    | None => exists e, out = Raised e /\ invalid_weakref model op ref w e after
    end.

  (* The deprecated GetObject returns Python None for a dead weakref. *)
  Definition legacy_value (obj : option O) := Some (match obj with None => py_none model | Some x => x end).

  Lemma read_created k obj cb w ref mid op out after :
    make_weak k obj cb w (Returned ref) mid -> read_weak op ref mid out after ->
    out = Returned (Some obj) /\ after = mid.
  Proof. intros [_ [_ Href]]. unfold read_weak. rewrite Href. auto. Qed.

  Definition detached (obj : O) w :=
    forall ref info, weak_view model w ref = Some info -> target info <> Some obj.
End Weakrefs.

(* ClearWeakRefs is a deallocation operation. The runtime supplies the
   pending notifications, which hold their own callback and weakref roots. *)
Record cleanup_model (W O E : Type) := {
  weak : weak_model W O E;
  detach : O -> W -> api_result (list (O * O)) E -> W -> Prop;
  notify : O -> O -> W -> api_result O E -> W -> Prop;
  drop_result : O -> W -> W -> Prop;
  unraisable : option O -> E -> W -> W -> Prop;
  release_roots : list (O * O) -> W -> W -> Prop
}.
Arguments weak {W O E} _.
Arguments detach {W O E} _.
Arguments notify {W O E} _.
Arguments drop_result {W O E} _.
Arguments unraisable {W O E} _.
Arguments release_roots {W O E} _.

Section Cleanup.
  Context {W O E : Type}.
  Variable model : cleanup_model W O E.
  Variable obj : O.

  Definition dead w ref :=
    exists info, weak_view (weak model) w ref = Some info /\ target info = None.

  Inductive notify_all : list (O * O) -> W -> W -> Prop :=
  | Finished w : notify_all [] w w
  | Next ref cb rest w result mid resumed after :
      detached (weak model) obj w -> dead w ref -> notify model cb ref w result mid ->
      (match result with
       | Returned v => drop_result model v mid resumed
       | Raised e => unraisable model (Some cb) e mid resumed
       end) ->
      notify_all rest resumed after -> notify_all ((ref, cb) :: rest) w after.

  Definition clear_weakrefs w after :=
    (exists jobs mid, detach model obj w jobs mid /\ detached (weak model) obj mid /\
      match jobs with
      | Returned pending => exists done, notify_all pending mid done /\
          release_roots model pending done after
      | Raised e => unraisable model None e mid after
      end) /\ detached (weak model) obj after.

  Lemma callback_observes_death ref cb rest w after :
    notify_all ((ref, cb) :: rest) w after ->
    detached (weak model) obj w /\ dead w ref /\
    exists resumed, notify_all rest resumed after.
  Proof. intros H. inversion H; subst. eauto. Qed.
End Cleanup.
