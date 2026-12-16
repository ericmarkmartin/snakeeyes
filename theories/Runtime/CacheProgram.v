From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* An executable profile of lookup. Callback state [S] may include a
   mutable table and a history. The accompanying multiset counts strong
   occurrences outside the pending-exception slot. *)
Record program (S Id : Type) := {
  mapping : S -> Id;
  exact : S -> Id -> bool;
  null_object : Id;
  spec_name : Id;
  flag_name : Id;
  query : bool -> Id * Id -> S -> api_result (option Id) Id * S;
  attribute : Id -> Id -> S -> api_result (option Id) Id * S;
  evaluate : Id -> S -> api_result bool Id * S;
  invoke : Id -> S -> api_result Id Id * S;
  dispose : Id -> option Id -> S -> S;
  prune : Id -> S -> S
}.
Arguments mapping {S Id} _.
Arguments exact {S Id} _.
Arguments null_object {S Id} _.
Arguments spec_name {S Id} _.
Arguments flag_name {S Id} _.
Arguments query {S Id} _.
Arguments attribute {S Id} _.
Arguments evaluate {S Id} _.
Arguments invoke {S Id} _.
Arguments dispose {S Id} _.
Arguments prune {S Id} _.

Section Registers.
  Context {S : Type} `{Countable Id}.
  Definition world := (S * gmultiset Id)%type.

  Definition issued {B} (item : B -> option Id) (out : api_result B Id) :=
    match out with Returned x => item x | Raised _ => None end.

  Definition target {B} (item : B -> option Id) (out : api_result B Id) :=
    match out with Returned x => item x | Raised e => Some e end.

  Definition register (rs : gmultiset Id) obj :=
    match obj with None => rs | Some x => rs ⊎ {[+ x +]} end.

  (* Capture occurs before the callback. A table query additionally
     records that outstanding mapping occurrence in the post-world,
     so its subsequent release follows the ordinary release rule. *)
  Definition reply {A B} (item : B -> option Id)
      (read : A -> S -> api_result B Id * S) (save : A -> option Id)
      a (w : world) : api_result B Id * world :=
    let r := read a w.1 in
    (r.1, (r.2, register (register w.2 (save a)) (issued item r.1))).

  Definition observe {A B} (item : B -> option Id)
      (read : A -> S -> api_result B Id * S) (save : A -> option Id)
      a : effect world B Id :=
    λ w out after, (out,after) = reply item read save a w.

  Lemma observe_at {A B} item (read : A -> S -> api_result B Id * S) save a w :
    let r := reply item read save a w in
    effect_at (observe item read save a) w r.1 r.2.
  Proof.
    intros r out after. unfold observe. fold r. destruct r. simpl. split.
    - intros Heq. by injection Heq.
    - by intros [-> ->].
  Qed.

  Variable p : program S Id.
  Definition mapping_input (a : Id * Id) := Some a.1.
  Definition item_query direct := observe id (query p direct) mapping_input.
  Definition field key := observe id (attribute p key) (λ _,None).
  Definition flag := observe (λ _,None) (evaluate p) (λ _,None).
  Definition waiter := observe (@Some Id) (invoke p) (λ _,None).

  Definition released x err (w : world) : world :=
    (dispose p x err w.1, w.2 ∖ {[+ x +]}).
  Definition trimmed e (w : world) : world :=
    (prune p e w.1, w.2).
End Registers.
Arguments world S Id {_ _}.
