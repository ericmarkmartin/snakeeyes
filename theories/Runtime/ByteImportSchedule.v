From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ImportLevel ImportBytes
  CacheScene ImportScene ImportSchedule ByteImportRunner ByteImportScene.
Require SnakeEyes.Runtime.CacheSchedule.

Definition answer k :=
  match k with
  | Encoded sc => outcome sc
  | DecodeError => Raised type_error
  | Repaired => Returned replacement
  | Rejected => Raised init_error
  | LastOwner => Returned transient
  end.

Local Notation clean x := (Release x None).
Local Notation read := CacheSchedule.read.
Definition hooks := [Auditing name 2 Missing;Loading name 2 Missing].

Definition append s target ev :=
  let t := cache s in State (plan s)
    (Scene (policy t) target (read_once t) (redirected t) (history t ++ [ev])) (imports s).
Definition from_empty target events calls :=
  State (Ordinary Empty) (Scene Empty target true false events) calls.

(* The outer name temporary remains held across the entire inner call
   and its error cleanup. A decoding error creates no such temporary. *)
Definition delivered k :=
  match k with
  | Encoded sc => append (final sc) (final_slot sc) (Release name (pending (outcome sc)))
  | DecodeError => initial k
  | Repaired => from_empty New
      (read ++ [Spec replacement] ++ read ++
       [clean replacement;clean name;clean replacement;clean name]) []
  | Rejected => from_empty Missing
      (read ++ [Release name (Some init_error);Trim init_error;Release name (Some init_error)]) hooks
  | LastOwner => from_empty Missing (read ++ [clean name;clean transient;clean name]) hooks
  end.

Definition closed k :=
  match answer k with
  | Returned x =>
      let target := match k with LastOwner => New | _ => slot (delivered k) end in
      append (delivered k) target (clean x)
  | Raised _ => delivered k
  end.

Lemma within_profile k : allowed (fixture k) (input k) (initial k).
Proof.
  destruct k; first [exact I|exists encoded; split; [done|split; [discriminate|done]]].
Qed.

Theorem recorded k :
  run_bytes (fixture k) (input k) (initial k) = (answer k,delivered k).
Proof. destruct k as [sc| | | |]; first destruct sc as [m| | | | | |]; first destruct m.
  all: by vm_compute.
Qed.

Theorem release_recorded k :
  close (fixture k) (answer k) (delivered k) = closed k.
Proof. destruct k as [sc| | | |]; first destruct sc as [m| | | | | |]; first destruct m.
  all: by vm_compute.
Qed.

Theorem closed_exact k :
  effect_at (close_request (bytes_profile (fixture k)) (input k))
    (initial k) (answer k) (closed k).
Proof.
  intros r t.
  by rewrite (closed_ok _ _ _ _ _ r t (correct k) (within_profile k) (recorded k))
    release_recorded.
Qed.
