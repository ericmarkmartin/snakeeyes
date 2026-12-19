From Stdlib Require Import ssreflect List ZArith.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Tracing CheckGraph Exception Errors
  ExceptionFields TraceAssignment CacheProgram ContextEdge ContextActions ContextCases.
Import ListNotations.

(* The old traceback points into the receiver's frame. Two reserved
   exceptions model successful construction of the distinct diagnostics.
   A retained caller reference keeps the traceback alive after clearing. *)
Definition here := Site src base
  (<[old := Some base]> (<[next := Some base]> (<[traceback_id := Some trace]>
    (<[locals_id := Some locals]> common)))).
Definition data := Metadata args_id None None false [] None singleton.
Definition seen := ContextActions.receiver here data.
Definition dynamic : exception_view (frame nat) nat nat :=
  {| instance := instance seen; instance_of := instance_of seen;
     class_of := class_of seen; class_valid := class_valid seen;
     instance_sound := instance_sound seen; subclass := subclass seen;
     subclass_refl := subclass_refl seen; group_items := group_items seen;
     traceback := λ w _,current w; handled := handled seen;
     none_object := none_object seen |}.

Definition failure why :=
  match why with DeleteTrace => old | WrongTraceType => next end.
Definition error why (w : frame nat) := (failure why,w).
Definition fields : field_model (frame nat) nat nat :=
  {| view := dynamic; args := λ _ _,args_id; linked := λ _ _ _,None;
     suppressed := λ _ _,false; type_name := λ _ _,[];
     is_trace := λ _ x,x = traceback_id;
     install := λ f e v w t,f = Trace ∧ e = src ∧ t = write w v;
     release_field := λ err x w t,t = release x err w;
     bad_trace := λ why w ex t,ex = failure why ∧ t = w |}.

Definition check (_ : frame nat) x := bool_decide (x = traceback_id).
Lemma accurate : TraceAssignment.accurate fields check.
Proof.
  intros w x. split; first apply bool_decide_eq_true.
  by intros ->.
Qed.
Lemma identifies w : instance_of (view fields) w src = Some src.
Proof. done. Qed.
Lemma commit_trace w v : commit fields Trace src v w (write w v).
Proof.
  split; first by repeat split. split; first done. split; last done.
  by intros [| |[|]].
Qed.
Lemma diagnostics why w : live (heap here (current w)) (failure why).
Proof. exists base. by destruct why. Qed.

Definition updated (w : frame nat) v := dispose (current w) None (write w v).
Definition step w input : api_result unit nat * frame nat :=
  match classify fields check w input with
  | Store v => (Returned tt,updated w v)
  | Reject why => (Raised (failure why),w)
  end.

Lemma replace_exact w v t : replace fields Trace src v w None t ↔ t = updated w v.
Proof.
  split.
  - intros (mid & [[_ [_ ->]] _] & Hdrop).
    change (clear_effect (release_field fields None) (current w) (write w v) t) in Hdrop.
    rewrite /updated. by destruct (current w).
  - intros ->. exists (write w v). split; first apply commit_trace.
    change (clear_effect (release_field fields None) (current w) (write w v) (updated w v)).
    rewrite /updated. by destruct (current w).
Qed.

Theorem exact_step w input out t :
  set_trace fields src w input out t ↔ (out,t) = step w input.
Proof.
  rewrite -(classify_exact fields check _ _ _ _ _ accurate) /step.
  destruct (classify fields check w input) as [why|v].
  - split; first by intros (ex & -> & -> & ->).
    intros [= -> ->]. by exists (failure why).
  - change (out = Returned tt ∧ replace fields Trace src v w None t ↔ (out,t) = (Returned tt,updated w v)).
    rewrite replace_exact. split; [by intros [-> ->]|by intros [= -> ->]].
Qed.

Definition original := Frame (Some traceback_id) [].
Definition assigned := Frame (Some traceback_id)
  [Installed (Some traceback_id); Released traceback_id (Some traceback_id) None].
Definition cleared := Frame None
  [Installed (Some traceback_id); Released traceback_id (Some traceback_id) None;
   Installed None; Released traceback_id None None].
Definition reserve := [src;singleton;args_id;old;next].
Definition callers := traceback_id :: reserve.
Definition initial_heap := heap here (current original).
Definition cleared_heap := heap here (current cleared).

Lemma cases :
  step original (Some traceback_id) = (Returned tt,assigned) ∧
  step assigned None = (Raised old,assigned) ∧
  step assigned (Some args_id) = (Raised next,assigned) ∧
  step assigned (Some singleton) = (Returned tt,cleared).
Proof. by vm_compute. Qed.
Lemma closed : heap_closed initial_heap.
Proof. apply check_closed_exact. by vm_compute. Qed.
Lemma inputs : rooted initial_heap (roots callers).
Proof. apply check_inputs. by vm_compute. Qed.
Lemma retained :
  object_at (sweep cleared_heap (roots callers)) traceback_id trace ∧
  object_at (sweep cleared_heap (roots callers)) locals_id locals.
Proof. by vm_compute. Qed.
Lemma gone :
  let garbage := candidates cleared_heap (roots reserve) in
  garbage !! traceback_id = Some trace ∧ garbage !! locals_id = Some locals ∧
  object_at (sweep cleared_heap (roots reserve)) src base.
Proof. by vm_compute. Qed.
