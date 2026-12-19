From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Tracing CheckGraph Errors
  ExceptionFields ContextEdge ContextActions ContextCases CacheProgram LastRoot ReleasePath.
Require SnakeEyes.Runtime.TraceCases.
Import ListNotations.

(* A traceback owns a frame and the frame owns a finalizable payload.
   The payload closes over the exception and the replacement traceback.
   Only the final release of this payload invokes user code. *)
Definition payload := old.
Definition target := next.
Definition target_frame := 8.
Definition empty := ordinary [].
Definition build (tb fr : object_record nat) :=
  Site src base
    (<[traceback_id := Some tb]> (<[locals_id := Some fr]>
    (<[payload := Some (ordinary [src;target])]> (<[target := Some (ordinary [target_frame])]>
    (<[target_frame := Some empty]> common))))).
Definition slot := build trace (ordinary [payload]).
Definition deferred := build empty (ordinary [payload]).
Definition ready := build empty empty.
Definition receiver := Frame (Some traceback_id) [].
Definition published := write receiver (Some target).
Definition result := nested payload None published.
Definition before := heap slot (current receiver).
Definition installed := heap slot (current published).
Definition waiting := heap deferred (current published).
Definition active := heap ready (current published).
Definition cleared := heap ready (current result).
Definition callers := [src;target;singleton].
Definition rs := roots callers.
Definition guarded keep := if keep then register rs (Some locals_id) else rs.

Lemma closed : heap_closed before.
Proof. apply check_closed_exact. by vm_compute. Qed.
Lemma inputs : rooted before rs.
Proof. apply check_inputs. by vm_compute. Qed.
Lemma retained_inputs : rooted before (roots (locals_id :: callers)).
Proof. apply check_inputs. by vm_compute. Qed.

Lemma chain : follow installed rs traceback_id [0;0] = Some (payload,active).
Proof. by vm_compute. Qed.
Lemma blocked :
  follow installed (guarded true) traceback_id [0;0] = None ∧
  follow installed (register rs (Some payload)) traceback_id [0;0] = None ∧
  follow installed (register rs (Some traceback_id)) traceback_id [0;0] = None.
Proof. by vm_compute. Qed.
Lemma first :
  last_root installed (guarded true) traceback_id = true ∧
  object_at installed traceback_id trace ∧
  peel installed traceback_id trace 0 = waiting ∧
  last_root waiting (guarded true) locals_id = false.
Proof. by vm_compute. Qed.
Lemma delayed : follow waiting rs locals_id [0] = Some (payload,active).
Proof. by vm_compute. Qed.

Lemma retired :
  let lost := candidates cleared rs in
  lost !! traceback_id = Some empty ∧ lost !! locals_id = Some empty ∧
  lost !! payload = Some (ordinary [src;target]) ∧
  object_at (sweep cleared rs) src base ∧
  object_at (sweep cleared rs) target (ordinary [target_frame]).
Proof. by vm_compute. Qed.

(* The field model observes the callback. The internal path indices
   certify when it can run before return. Only these two root sets are
   admitted as release environments for this fixture. *)
Definition finish keep :=
  match follow installed (guarded keep) traceback_id [0;0] with
  | Some (x,_) => nested x None published
  | None => published
  end.

Definition fields : field_model (frame nat) nat nat :=
  let base := TraceCases.fields in
  {| view := view base; args := args base; linked := linked base;
     suppressed := suppressed base; type_name := type_name base;
     is_trace := λ _ x,x = traceback_id ∨ x = target;
     install := install base;
     release_field := λ err x w t,err = None ∧ x = traceback_id ∧ w = published ∧
       ∃ keep,t = finish keep;
     bad_trace := bad_trace base |}.

Lemma assign keep :
  set_trace fields src receiver (Some target) (Returned tt) (finish keep).
Proof.
  apply SetTrace; [by right|done|]. exists published.
  split; first exact (TraceCases.commit_trace receiver (Some target)).
  split; first done. split; first done. split; first done. by exists keep.
Qed.

Lemma outcomes :
  finish false = result ∧ current result = None ∧
  history result = [Installed (Some target); Observed payload (Some target) None;
    Installed None; Released target None None; Released target None None;
    Released payload None None] ∧
  finish true = published ∧ current published = Some target.
Proof. by vm_compute. Qed.
