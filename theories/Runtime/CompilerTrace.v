From Stdlib Require Import ZArith List String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata Compilation
  CompilerStages CompilerModes CompilerScene.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive scenario :=
  | Single | File | Alias | Escape
  | BadStart | FileBeforeStart | Allocate | Reject | Syntax | Generate
  | BadSignature | ValidSignature | DenySignature.

Definition request k :=
  match k with
  | Single => Some Interactive
  | File | Allocate | Generate => Some ModuleInput
  | BadStart | FileBeforeStart => None
  | BadSignature | ValidSignature | DenySignature => Some Signature
  | _ => Some Expression
  end.
Definition fault k :=
  match k with
  | FileBeforeStart => PathFailure
  | Allocate => NoMemory
  | Reject | DenySignature => Refused
  | Syntax | BadSignature => Malformed
  | Generate => Unwritable
  | _ => Normal
  end.
Definition raw k :=
  match k with
  | Single => ascii "x = 1"
  | File => ascii "x = 1; y = 2"
  | Generate => ascii "return"
  | Reject => ascii "denied()"
  | Syntax => ascii "x ="
  | BadSignature => ascii "(int) -> "
  | ValidSignature | DenySignature => ascii "(int) -> str"
  | _ => ascii "1"
  end.
Definition file_bytes k :=
  match k with Alias => ascii "1" | Escape => escaped | _ => ascii "audit-test" end.
Definition file_name k :=
  match k with Escape => escape_name | _ => file_bytes k end.
Definition arguments k : inputs := (raw k,file_bytes k).
Definition begin k := initial (fault k).

(* The expectation table does not execute any of the service functions.
   In particular no arena is closed if reservation failed. *)
Definition outcome k :=
  match k with
  | FileBeforeStart => Raised path_error
  | BadStart => Raised invalid_error
  | Allocate => Raised arena_error
  | Reject | DenySignature => Raised denied
  | Syntax | BadSignature => Raised parse_error
  | ValidSignature => Raised signature_error
  | Generate => Raised emit_error
  | _ => Returned code_id
  end.

Definition after_parse k symbol :=
  match k with
  | BadSignature | Syntax => []
  | ValidSignature => [Unsupported]
  | _ => [Produce symbol]
  end.
Definition after_audit k symbol :=
  match k with
  | Reject | DenySignature => []
  | _ => Analyze symbol :: after_parse k symbol
  end.
Definition after_read k :=
  match k with
  | FileBeforeStart => []
  | BadStart => [Invalid;Drop path_id (Some invalid_error)]
  | Allocate => [Reserve;Drop path_id (Some arena_error)]
  | _ =>
      let e := pending (outcome k) in
      [Reserve;Audit (raw k) path_id] ++
      after_audit k (default Expression (request k)) ++
      [FreeArena e;Drop path_id e]
  end.
Definition artifact_for k :=
  match outcome k,request k with
  | Returned _,Some symbol => Some (Artifact symbol (raw k) (file_name k))
  | _,_ => None
  end.
Definition final k :=
  Scene (fault k) None (artifact_for k) (ReadName (file_bytes k) :: after_read k).
Definition complete k :=
  let t := final k in
  match outcome k with
  | Returned _ => Scene (fault k) None None (history t ++ [Drop code_id None])
  | Raised _ => t
  end.

Theorem recorded k :
  CompilerModes.run services (request k) (arguments k) (begin k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Lemma retired k :
  match outcome k with
  | Returned x => remove x None (final k)
  | Raised _ => final k
  end = complete k.
Proof. by destruct k. Qed.

Lemma file_recorded k co :
  outcome k = Returned co ->
  ∃ symbol, request k = Some symbol ∧ symbol ≠ Signature ∧ co = code_id ∧
    issued (final k) = Some (Artifact symbol (raw k) (file_name k)) ∧
    decoded (file_bytes k) = Some (file_name k) ∧ active (final k) = None.
Proof.
  destruct k; try discriminate; intros [= <-];
    eexists; (split; [reflexivity | by repeat split]).
Qed.
