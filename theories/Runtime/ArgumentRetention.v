From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge ContextActions
  ContextCases ExceptionFields ArgsFinalizer ArgumentSwap ArgumentOrder RetainedSwap.
Import ListNotations.

(* The saved old tuple is externally held. Either the caller passes
   a different tuple or that very reference supplies the input loan.
   The narrow profile records changes of field value. Ordinary count
   changes leave its history untouched. *)
Definition input (alias : bool) := if alias then old else target.
Definition other (alias : bool) := if alias then target else old.
Definition status (alias : bool) := if alias then original else published.
Definition received := save rs old.
Definition returned alias := save received (input alias).
Definition change (w : frame nat) v :=
  if bool_decide (v = current w) then w else write w v.
Definition model : field_model (frame nat) nat nat :=
  {| view := view fields; args := args fields; linked := linked fields;
     suppressed := suppressed fields; type_name := type_name fields; is_trace := is_trace fields;
     install := λ f e v w t,f = Args ∧ e = src ∧ is_Some v ∧ t = change w v;
     release_field := λ _ _ w t,t = w; bad_trace := bad_trace fields |}.

Definition at_return order alias :=
  swap model (λ _ _ a b,b = a) order src (input alias) original None
    (input alias) (status alias).

Lemma changing alias : change original (Some (input alias)) = status alias.
Proof. by destruct alias. Qed.
Lemma installs alias :
  commit model Args src (Some (input alias)) original (status alias).
Proof.
  split; first by repeat split; [eexists|rewrite changing].
  split; first by destruct alias. split; last done. by intros [| |[|]].
Qed.
Lemma retained_answer order alias : at_return order alias.
Proof. by apply RetainedSwap.observation; first apply installs. Qed.
Lemma quiet twice alias :
  kept (heap (live_site twice) (Some (input alias))) received None old.
Proof. apply saved. Qed.

Lemma counts alias :
  multiplicity old (returned alias) = (if alias then 2 else 1) ∧
  multiplicity target (returned alias) = (if alias then 1 else 2).
Proof. by destruct alias; vm_compute. Qed.

(* After the client, the finalizer is triggered in one of two ways.
   A distinct answer remains live while the extra caller reference is
   released. On self-assignment the original input is given back, the
   field is replaced separately, and the answer itself is dropped last. *)
Definition outstanding (alias : bool) := if alias then AfterDrop else BeforeDrop.

Lemma delayed :
  returned false = register (ledger (outstanding false)) (Some old).
Proof. exact (permute BeforeDrop). Qed.
