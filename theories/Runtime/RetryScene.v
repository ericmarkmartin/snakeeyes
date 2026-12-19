From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EvalScene CacheProgram
  ExtendedScene ExtendedTrace CheckedProgram CheckedTrace RetryCapture.
Import ListNotations.

(* The interpreter keeps one callback configuration across both calls.
   Changing a name in the argument vector does not reset its history. *)
Inductive trial :=
  | Immediate | Corrected | ReturnsDefaults | RaisesAfterCorrection
  | RaisesTwice | NoVector | RecoversVector.

Definition setting t :=
  match t with
  | ReturnsDefaults => ReturnDefaults
  | RaisesAfterCorrection | RaisesTwice => BodyError
  | NoVector => NoStorage
  | _ => Aliases
  end.

Definition before t :=
  match t with Immediate | RaisesTwice => Aliases | _ => Duplicate end.
Definition phase t :=
  match t with Immediate => Aliases | RaisesTwice => BodyError
  | NoVector | RecoversVector => NoStorage | _ => Duplicate end.
Definition saved t := pending (outcome (phase t)).
Definition answer t := outcome (setting t).
Definition start t :=
  initial (match t with RecoversVector => NoStorage | _ => setting t end).

(* The same reporting policy runs throughout a trial. A transient
   shortage ends when the reporter returns. The state still records
   cleanup of the partial activation from the failed allocation. *)
Definition announce t (s : scene) :=
  (memory_error,match t with
    | RecoversVector => Scene Aliases (active s) (history s)
    | _ => s end).
Definition between t := Scene (setting t) None (trace (phase t)).
Definition finish t :=
  match saved t with
  | None => between t
  | Some _ => Scene (setting t) None (trace (phase t) ++ trace (setting t))
  end.

Definition invoke t k := CheckedProgram.run services (announce t) (input k).

Lemma first t : invoke t (before t) (start t) = (outcome (phase t),between t).
Proof. destruct t; by vm_compute. Qed.

Lemma second t e :
  saved t = Some e -> invoke t Aliases (between t) = (answer t,finish t).
Proof. destruct t; try discriminate; by vm_compute. Qed.

Theorem schedule t :
  RetryCapture.run (invoke t (before t)) (λ _,invoke t Aliases) (start t) =
    (saved t,answer t,finish t).
Proof.
  rewrite /RetryCapture.run first. destruct t; by vm_compute.
Qed.

Lemma same_error_twice :
  history (finish RaisesTwice) = trace BodyError ++ trace BodyError ∧
  saved RaisesTwice = Some body_error ∧ answer RaisesTwice = Raised body_error.
Proof. done. Qed.

Lemma captured_name_error :
  saved RaisesAfterCorrection = Some arity_error ∧
  answer RaisesAfterCorrection = Raised body_error ∧
  history (finish RaisesAfterCorrection) = trace Duplicate ++ trace BodyError.
Proof. done. Qed.

Lemma transient :
  history (between RecoversVector) = trace NoStorage ∧
  active (between RecoversVector) = None ∧
  history (finish RecoversVector) = trace NoStorage ++ trace Aliases ∧
  saved RecoversVector = Some memory_error ∧ answer RecoversVector = Returned value.
Proof. done. Qed.
