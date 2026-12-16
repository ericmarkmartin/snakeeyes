From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BufferAccess KeywordFinalizer.

(* The client copies the predicate result before the release callback
   can change the caller's integer. Errors leave rollback to the parser. *)
Definition saved how : api_result Z nat :=
  match status how with
  | Returned _ => Returned 1%Z
  | Raised e => Raised e
  end.
Definition after_call how :=
  match how with Add => note Release (finished how) | _ => finished how end.
Definition observed (changed : Z) how :=
  match how with Add => changed | _ => 1%Z end.

Fixpoint releases (events : list event) : nat :=
  match events with
  | [] => 0
  | Release :: rest => S (releases rest)
  | _ :: rest => releases rest
  end.

Theorem single_release how :
  releases (history (after_call how)) = 1 /\ pending (saved how) = pending (status how).
Proof. by destruct how; vm_compute. Qed.

(* This profile only specializes the release part of the buffer API.
   The acquisition and failure services can be arbitrary. The release
   hook has permission to modify the flag, paired with its world here. *)
Definition write_back (changed : Z) (s : world * Z) :=
  (note Release s.1,match mode s.1 with Add => changed | _ => s.2 end).

Definition observer {B T} (m : access_model (world * Z) nat B unit T nat) (changed : Z) :=
  {| get_slot := get_slot m;
     get_effect := get_effect m;
     buffer_failure := buffer_failure m;
     release_slot := λ _ _, Some tt;
     release_effect := λ _ _ _ s mid, mid = write_back changed s;
     release_owner := λ _ _ mid after, after = mid |}.

Lemma released {B T} (m : access_model (world * Z) nat B unit T nat) changed i err s after :
  release (observer m changed) i err s after <-> after = write_back changed s.
Proof.
  split.
  - by intros (mid & -> & ->).
  - intros ->. by exists (write_back changed s).
Qed.

Lemma release_success {B T} (m : access_model (world * Z) nat B unit T nat) changed i after :
  release (observer m changed) i None (finished Add,1%Z) after <->
    after = (after_call Add,observed changed Add).
Proof. apply released. Qed.
