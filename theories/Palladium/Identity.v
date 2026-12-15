From Stdlib Require Import Bool ZArith.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language Sequences ListEdits ListTransfer.

(* Two captured receivers. Other dynamically loaded objects need
   not be sequences. A guard checks identity without Python equality
   dispatch. On mismatch it raises the model's reserved exception,
   which TryCall transfers to a new local in its failure branch. *)
Inductive side := First | Second.
Global Instance side_eq_dec : EqDecision side.
Proof. solve_decision. Defined.

Definition duo A := (A * A)%type.
Definition pick {A} (d : duo A) s := match s with First => d.1 | Second => d.2 end.
Definition other s := match s with First => Second | Second => First end.
Definition focused {A} s (a b : A) : duo A := match s with First => (a,b) | Second => (b,a) end.
Definition change_one {A} s a (d : duo A) := focused s a (pick d (other s)).
Definition separate {A} (d : duo A) := d.1 ≠ d.2.

Lemma pick_focus {A} s (a b : A) : pick (focused s a b) s = a.
Proof. by destruct s. Qed.
Lemma pick_other {A} s (a b : A) : pick (focused s a b) (other s) = b.
Proof. by destruct s. Qed.

Inductive paired_call :=
  | ApplyHook (f : hook)
  | RequireIdentity (s : side)
  | EditList (op : list_edit side)
  | MayRaiseAfter (f : hook)
  | TransferList (op : transfer side).

(* A user callback delegates to a primitive. It can signal the
   reserved exception after that primitive has returned. The caller
   cannot infer whether an exceptional exit committed the change. *)
Definition finishing {W Id : Type} (fault : Id)
    (action : Id -> W -> api_result unit Id -> W -> Prop) x w out after :=
  ∃ prior, action x w prior after ∧ (out = prior ∨ out = Raised fault).

Section Model.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable receivers : duo Id.
  Local Notation world := (sequence_state Id).

  Definition guard_action s x (w : world) (out : api_result unit Id) after :=
    after = w ∧
    ((x = pick receivers s ∧ out = Returned tt) ∨
      (x ≠ pick receivers s ∧ out = Raised fault)).

  Definition paired_model : runtime_model world Id length_slot paired_call :=
    RuntimeModel limit effective_slot (λ _ w e after, e = fault ∧ after = w)
      (λ k x w out after, out = slot_result limit fault k x w ∧ after = w)
      (λ f, match f with
            | ApplyHook k => hook_action fault k
            | RequireIdentity s => guard_action s
            | EditList op => edit_action fault (pick receivers) op
            | MayRaiseAfter k => finishing fault (hook_action fault k)
            | TransferList op => transfer_action (pick receivers) op
            end)
      (item_action fault) (λ _ e, e = fault).

  Definition identity_of (x : Id) :=
    if decide (x = receivers.1) then Some First
    else if decide (x = receivers.2) then Some Second
    else None.

  Lemma identity_exact x s :
    separate receivers -> (identity_of x = Some s <-> x = pick receivers s).
  Proof.
    destruct s; unfold identity_of, separate, pick; simpl;
      repeat case_decide; intuition congruence.
  Qed.
End Model.

(* A symbolic origin is shared by copies. A new item receives a fresh
   origin. Its possible identities are the two known receivers and
   an unclassified object, represented by None. *)
Record hint := Hint { origin : nat; candidates : list (option side) }.
Definition initial_hints := [Hint 0 [Some First]; Hint 1 [Some Second]].
Definition fresh_hint (hints : list hint) :=
  Hint (length hints) [Some First; Some Second; None].
Definition known_receiver h :=
  match candidates h with [Some s] => Some s | _ => None end.
Definition possible s same h :=
  filter (λ k, bool_decide (k = Some s) = same) (candidates h).
Definition reachable_test s same h := bool_decide (possible s same h ≠ []).
Definition refine_one s same key h :=
  if decide (origin h = key)
  then Hint (origin h) (possible s same h) else h.
Definition refine_all s same key (hs : list hint) := refine_one s same key <$> hs.
