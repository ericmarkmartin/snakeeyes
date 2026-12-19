From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ContextEdge TraceAssignment.
From SnakeEyes.CAPI Require Import HandleTable.
From SnakeEyes.CPython Require Import ProtocolCode TypeChecks Headers HeaderTests
  ExceptionTraceFrame ExceptionTraceReturn ExceptionTraceStore ExceptionTraceClear
  ExceptionTraceCheck ExceptionTraceEntry.

Section Profile.
  Context {W : Type} `{Countable Id}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable e : traceback_symbols.
  Variable cls : Id.
  Variable check : W -> Id -> bool.
  Local Notation ptr := (address tab).
  Local Notation src := (owner site).
  Local Notation none := (none_object (view m)).
  Local Notation graph w := (ContextEdge.heap site (traceback (view m) w src)).

  (* Numeric addresses are compared in Caesium. Injectivity of the
     location table alone only distinguishes complete locations. *)
  Definition trace_profile w :=
    accurate m check ∧ tb_type e = ptr cls ∧ tb_none e = ptr none ∧
    live (graph w) cls ∧ live (graph w) none ∧
    (∀ x d, object_at (graph w) x d -> (check w x = true ↔ class_id d = cls)) ∧
    (∀ x y, live (graph w) x -> live (graph w) y ->
       (ptr x).2 = (ptr y).2 -> x = y).

  Lemma trace_profile_tests w x d :
    trace_profile w -> heap_closed (graph w) -> object_at (graph w) x d ->
    same_type (ptr (class_id d)) (tb_type e) = check w x ∧
    same_type (ptr x) (tb_none e) = bool_decide (x = none).
  Proof.
    intros (_ & Htype & Hnone & Hcls & Hlive & Hcheck & Hsep) Hclosed Hx.
    specialize (Hcheck x d Hx).
    have Htx : live (graph w) (class_id d) := live_class _ _ (class_of_live _ _ _ Hclosed Hx).
    rewrite Htype Hnone /same_type. split.
    - destruct (check w x) eqn:Hb.
      + rewrite (proj1 Hcheck eq_refl). by apply bool_decide_eq_true.
      + apply bool_decide_eq_false. intros Heq.
        apply (Hsep _ _ Htx Hcls) in Heq. by apply Hcheck in Heq.
    - case_bool_decide as Heq.
      + have -> : x = none by eapply Hsep; [by eexists|done|done]. by rewrite bool_decide_true.
      + symmetry. apply bool_decide_eq_false. by intros ->.
  Qed.

  Context `{!refinedcG Σ}.

  Definition trace_action (op : action Id) (Φ : val -> iProp Σ) :=
    match op with
    | Reject why => tb_reject e why (Φ (i2v (-1) i32))
    | Store None => tb_clear e (ptr src) (Φ (i2v 0 i32))
    | Store (Some x) => tb_store e (ptr src) (ptr x) (Φ (i2v 0 i32))
    end.

  Definition trace_tests getter :=
    (fntbl_entry getter impl_Py_TYPE ∗
      fntbl_entry (tb_check e) (impl_Py_IS_TYPE getter))%I.

  Lemma trace_member_branch getter w x d Φ :
    trace_profile w -> heap_closed (graph w) -> object_at (graph w) x d ->
    trace_tests getter -∗ class_cells ptr (graph w) -∗
    (class_cells ptr (graph w) -∗ trace_action (classify m check w (Some x)) Φ) -∗
    traceback_branch e (ptr src) (ptr x) Φ.
  Proof.
    iIntros (Hprofile Hclosed Hx) "[Hget Hcheck] Hheaders Hnext".
    have [Htest Hsame] := trace_profile_tests w x d Hprofile Hclosed Hx.
    destruct Hprofile as (_ & Htype & Hnone & Hcls & Hlive & _).
    have Hnz : ptr x ≠ NULL_loc by intros Heq; apply (nonnull tab x); rewrite Heq.
    rewrite /traceback_branch decide_False; last done.
    iExists (class_cells ptr (graph w)), (check w x).
    iSplit; first by iApply class_cell_valid; eexists.
    iSplit.
    { rewrite -Htest Htype. by iApply (class_is_type _ _ _ _ _ _ _ Hclosed Hx Hcls
        with "Hget Hcheck"). }
    iSplit. { rewrite Hnone. iIntros "_". by iApply class_cell_valid. }
    iFrame "Hheaders". iIntros "Hheaders". iSpecialize ("Hnext" with "Hheaders").
    rewrite /tb_selected /tb_other /classify Hsame.
    destruct (check w x); first done. by case_bool_decide.
  Qed.
End Profile.
