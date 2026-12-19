From Stdlib Require Import ssreflect List Bool.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph Errors ExceptionFields
  CacheProgram LastRoot RootDrain TupleRelease ContextEdge ContextActions ContextCases.
Import ListNotations.

(* The owner has a separate strong edge to a spare tuple. The old
   argument tuple contains one or two occurrences of the same object.
   Its finalizer reads and replaces the arguments before returning. *)
Definition payload := traceback_id.
Definition target := next.
Definition spare := args_id.
Definition tuple xs := ObjectRecord 0 (TupleItems xs) ∅ [].
Definition items (twice : bool) := if twice then [payload;payload] else [payload].
Definition closure := ordinary [src;target;spare].
Definition build (previous : option (object_record nat)) :=
  Site src (ordinary [spare])
    (<[old := previous]> (<[payload := Some closure]>
    (<[target := Some (tuple [7])]> (<[spare := Some (tuple [8])]>
    (<[7 := Some (ordinary [])]> (<[8 := Some (ordinary [])]> common)))))).
Definition live_site twice := build (Some (tuple (items twice))).
Definition site := build None.
Definition original := Frame (Some old) [].
Definition published := write original (Some target).
Definition seen := observe payload (Some target) None published.
Definition assigned := release target None (write seen (Some spare)).
Definition returned := release spare None assigned.
Definition disposed := release target None returned.
Definition result := release payload None disposed.
Definition completion (keep : bool) := if keep then published else result.
Definition expected (keep : bool) := if keep then target else spare.
Definition before twice := heap (live_site twice) (current original).
Definition installed twice := heap (live_site twice) (current published).
Definition active := heap site (current published).
Definition final := heap site (current result).
Definition callers := [src;target;spare;singleton].
Definition rs := roots callers.
Definition payload_root := register rs (Some payload).

Lemma closed twice : heap_closed (before twice).
Proof. apply check_closed_exact. by destruct twice; vm_compute. Qed.
Lemma inputs twice : rooted (before twice) rs.
Proof. apply check_inputs. by destruct twice; vm_compute. Qed.
Lemma shape twice : plain (installed twice) old (tuple (items twice)) (items twice).
Proof. by destruct twice; repeat split. Qed.
Lemma last twice : last_root (installed twice) rs old = true.
Proof. by destruct twice; vm_compute. Qed.
Lemma retained twice (keep : bool) :
  last_root (installed twice) (if keep then register rs (Some old) else rs) old = negb keep.
Proof. destruct keep; [by destruct twice; vm_compute|apply last]. Qed.
Lemma empty_slot twice : <[old := None]> (installed twice) = active.
Proof. by destruct twice; vm_compute. Qed.
Lemma queued twice :
  pinned rs (rev (items twice)) = if twice then register payload_root (Some payload) else payload_root.
Proof. by destruct twice; vm_compute. Qed.

(* A second occurrence delays the finalizer. The other roots have
   no path back to the payload once the tuple leaves the live graph. *)
Lemma once :
  last_root active payload_root payload = false ∧ last_root active rs payload = true.
Proof. by vm_compute. Qed.

Definition data := Metadata spare None None false [] None singleton.
Definition argument w := default spare (current w).
Definition fields : field_model (frame nat) nat nat :=
  {| view := ContextActions.receiver site data; args := λ w _,argument w;
     linked := λ _ _ _,None; suppressed := λ _ _,false; type_name := λ _ _,[];
     is_trace := λ _ _,False;
     install := λ f e v w t,f = Args ∧ e = src ∧ is_Some v ∧ t = write w v;
     release_field := λ err x w t,t = release x err w ∨
       (err = None ∧ x = old ∧ w = published ∧ ∃ keep,t = completion keep);
     bad_trace := λ _ _ _ _,False |}.
Definition slot w := Some (argument w).

Lemma commit_args w x : commit fields Args src (Some x) w (write w (Some x)).
Proof.
  split; first by repeat split; eexists.
  split; first done. split; last done. by intros [| |[|]].
Qed.
Lemma nested_exact t :
  replace fields Args src (Some spare) seen None t -> t = assigned.
Proof.
  intros (mid & [[_ [_ [_ ->]]] _] & Hdrop).
  change (t = assigned ∨ (@None nat = None ∧ target = old ∧
    write seen (Some spare) = published ∧ ∃ keep,t = completion keep)) in Hdrop.
  destruct Hdrop as [->|(_ & Hbad & _)]; first done. discriminate.
Qed.
Lemma api keep :
  replace fields Args src (Some target) original None (completion keep) ∧
  args fields (completion keep) src = expected keep.
Proof.
  split; last by destruct keep.
  exists published. split; first apply commit_args. right. repeat split. by exists keep.
Qed.
Lemma visible :
  replace fields Args src (Some target) original None result ∧
  args fields published src = target ∧ args fields result src = spare ∧
  history result = [Installed (Some target); Observed payload (Some target) None;
    Installed (Some spare); Released target (Some spare) None; Released spare (Some spare) None;
    Released target (Some spare) None; Released payload (Some spare) None].
Proof.
  split; last done. exact (proj1 (api false)).
Qed.

Lemma survives :
  candidates final rs !! payload = Some closure ∧
  object_at (sweep final rs) src (ordinary [spare;spare]) ∧
  object_at (sweep final rs) target (tuple [7]) ∧
  object_at (sweep final rs) spare (tuple [8]).
Proof. by vm_compute. Qed.
