From Stdlib Require Import ZArith List Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Text WideText Compilation CompilerStages CompilerModes.
Import ListNotations.
Local Open Scope list_scope.

(* A single compilation, with private arena and parser state. The
   integer labels denote graph objects. A file and a code result
   intentionally have different identities. *)
Definition path_id := 1.
Definition code_id := 2.
Definition path_error := 3.
Definition arena_error := 4.
Definition denied := 5.
Definition parse_error := 6.
Definition emit_error := 7.
Definition signature_error := 8.
Definition invalid_error := 9.

Inductive issue := Normal | PathFailure | NoMemory | Refused | Malformed | Unwritable.
Inductive event :=
  | ReadName (raw : text)
  | Reserve
  | Audit (raw : text) (file : nat)
  | Analyze (k : start)
  | Produce (k : start)
  | Unsupported | Invalid
  | FreeArena (err : option nat)
  | Drop (x : nat) (err : option nat).

Record artifact := Artifact { kind : start; input : text; spelling : text }.
Record scene := Scene {
  problem : issue;
  active : option text;
  issued : option artifact;
  history : list event
}.
Definition initial p := Scene p None None [].
Definition log s e := Scene (problem s) (active s) (issued s) (history s ++ [e]).

(* The filename service covers ASCII and one surrogateescape example.
   The table does not attempt to implement Python's filesystem codec. *)
Definition escaped : text := [255%Z].
Definition escape_name : text := [56575%Z].
Definition ascii_byte (z : Z) := ((0 <=? z) && (z <? 128))%Z.
Definition decoded raw :=
  if bool_decide (raw = escaped) then Some escape_name
  else if forallb ascii_byte raw then Some raw else None.

Lemma decoded_valid raw name : decoded raw = Some name -> valid_text name.
Proof.
  unfold decoded. destruct (bool_decide (raw = escaped)).
  - intros [= <-]. apply all_codepoints. done.
  - destruct (forallb ascii_byte raw) eqn:H; last discriminate.
    intros [= <-]. apply all_codepoints. rewrite !forallb_forall in H |- *.
    intros x Hx. specialize (H x Hx).
    rewrite /is_codepoint /ascii_byte !andb_true_iff !Z.leb_le Z.ltb_lt in H |- *. lia.
Qed.

Definition read raw s :=
  let u := log s (ReadName raw) in
  match problem s, decoded raw with
  | PathFailure, _ | _, None => (Raised path_error,u)
  | _, Some name => (Returned path_id,Scene (problem u) (Some name) (issued u) (history u))
  end.
Definition remove x err s :=
  Scene (problem s) (if Nat.eqb x path_id then None else active s)
    (if Nat.eqb x code_id then None else issued s) (history s ++ [Drop x err]).

Definition reserve s :=
  (match problem s with NoMemory => Raised arena_error | _ => Returned tt end,log s Reserve).
Definition audit (a : CompilerStages.source nat) s :=
  (match problem s with Refused => Raised denied | _ => Returned tt end,
    log s (Audit a.1 a.2)).
(* A parser token carries its source bytes to code generation. The
   effect schedule chooses which service raises. *)
Definition analyze k (a : CompilerStages.source nat) s :=
  (match problem s with Malformed => Raised parse_error | _ => Returned a.1 end,
    log s (Analyze k)).
Definition generate k (tree : text) s :=
  let t := log s (Produce k) in
  match problem s,active s with
  | Unwritable,_ | _,None => (Raised emit_error,t)
  | _,Some name => (Returned code_id,
      Scene (problem t) (active t) (Some (Artifact k tree name)) (history t))
  end.

Definition services : callbacks scene nat text := {|
  file := read;
  drop := remove;
  allocate := reserve;
  free := λ _ err s,log s (FreeArena err);
  notify := audit;
  parse := analyze;
  emit := λ k a,generate k a.2;
  invalid := λ s,(invalid_error,log s Invalid);
  unsupported := λ _ s,(signature_error,log s Unsupported)
|}.
