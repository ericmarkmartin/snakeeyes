From Stdlib Require Import ssreflect.
From stdpp Require Import base decidable.
From SnakeEyes.Runtime Require Import Result Errors ExceptionFields.

(* The C null pointer requests deletion. A reference to Python None
   requests a clear. The two calls differ before any edge exchange. *)
Inductive action (O : Type) :=
| Reject (why : trace_error)
| Store (value : option O).
Arguments Reject {O} _.
Arguments Store {O} _.

Section Assignment.
  Context {W O E : Type} `{!EqDecision O}.
  Variable m : field_model W O E.
  Variable check : W -> O -> bool.
  Local Notation singleton := (none_object (view m)).
  Definition accurate := ∀ w x,
    (check w x = true ↔ is_trace m w x) ∧ (x = singleton -> check w x = false).

  Definition classify w input :=
    match input with
    | None => Reject DeleteTrace
    | Some x => if check w x then Store (Some x)
                else if bool_decide (x = singleton) then Store None else Reject WrongTraceType
    end.

  Definition execute e w op out t :=
    match op with
    | Reject why => ∃ ex,out = Raised ex ∧ bad_trace m why w ex t
    | Store v => out = Returned tt ∧ replace m Trace e v w None t
    end.

  Lemma selected w input x : classify w input = Store (Some x) -> input = Some x.
  Proof.
    destruct input as [y|]; last done. rewrite /classify.
    destruct (check w y); first by intros [= ->].
    by destruct (bool_decide (y = singleton)).
  Qed.

  Lemma clear w : accurate -> classify w (Some singleton) = Store None.
  Proof. intros Hok. by rewrite /classify (proj2 (Hok w _) eq_refl) bool_decide_true. Qed.

  Theorem classify_exact e w input out t :
    accurate -> (execute e w (classify w input) out t ↔ set_trace m e w input out t).
  Proof.
    intros Hok. split.
    - destruct input as [x|]; last by intros (ex & -> & Hbad); constructor.
      destruct (Hok w x) as [Hcheck Hnone]. rewrite /classify.
      destruct (check w x) eqn:Hx.
      + intros [-> Hstep]. apply SetTrace; [by apply Hcheck|by intros Heq; specialize (Hnone Heq)|done].
      + case_bool_decide as Heq.
        * intros [-> Hstep]. subst x. by apply ClearTrace.
        * intros (ex & -> & Hbad). apply InvalidTrace; [by intros H; apply Hcheck in H|done|done].
    - intros Hset. inversion Hset as [? Hstep|tb ? Htb Hcmp Hstep|ex ? Hbad|obj ex ? Hobj Hcmp Hbad]; subst.
      + by rewrite clear.
      + have Hx := proj2 (proj1 (Hok w tb)) Htb. by rewrite /classify Hx.
      + by eexists.
      + rewrite /classify. destruct (check w obj) eqn:Hx.
        * exfalso. apply (proj1 (proj1 (Hok w obj))) in Hx. contradiction.
        * case_bool_decide as Heq; first done. by eexists.
  Qed.
End Assignment.
