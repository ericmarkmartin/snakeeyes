From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck Thread VectorFields
  BoundVector PackedCallFrame PackedCallError PackedCallRead PackedCall.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma packed_layout :
  ly_size PackedCallCode.struct__typeobject = 416%nat ∧
  offset_of (sl_members PackedCallCode.struct__typeobject) "tp_vectorcall_offset" = Some 56%nat ∧
  offset_of (sl_members PackedCallCode.struct__typeobject) "tp_name" = Some 24%nat.
Proof. done. Qed.

Section Loan.
  Context `{!refinedcG Σ}.

  (* Access via the ordinary dispatcher's field predicate is sufficient
     on a resolved vector target. This implication uses the fact that
     Some fn rules out both a missing flag and a NULL instance word. *)
  Lemma pk_lend p fn info :
    vector_fields p (Some fn) info -∗
    pk_fields p (vi_type info) (vi_offset info) (Some fn) (vi_share info) ∗
    (pk_fields p (vi_type info) (vi_offset info) (Some fn) (vi_share info) -∗
     vector_fields p (Some fn) info).
  Proof.
    rewrite /vector_fields /pk_fields.
    iIntros "(Hobj & Hflags & Hmember)".
    destruct (feature (vi_flags info) vector_bit).
    2: { iDestruct "Hmember" as %Habs. discriminate. }
    iDestruct "Hmember" as "(%Hoff & Hfield & Hword)".
    rewrite bool_decide_false; last lia.
    iSplitL "Hobj Hfield Hword"; first by iFrame.
    iIntros "(Hobj & Hfield & Hword)". by iFrame.
  Qed.

  Lemma wp_pk_selected {W E} (runtime : W -> option E -> iProp Σ)
      env e api t p a k w (Φ : val -> iProp Σ) :
    pk_entries env e api -∗ thread_get runtime (vc_get env) t -∗ runtime w None -∗
    (runtime w None -∗ ∃ fn info, vector_fields p (Some fn) info ∗
      (vector_fields p (Some fn) info -∗
       WP bc_vector_call (pk_invoke e) t (fn_loc fn) p a k {{ Φ }})) -∗
    WP call_three api p (val_of_loc a) k {{ Φ }}.
  Proof.
    iIntros "Hcode Hget Hw Hrun".
    iApply (wp_PyVectorcall_Call with "Hcode Hget Hw").
    iIntros "Hw". iDestruct ("Hrun" with "Hw") as (fn info) "[Hfields Hrun]".
    iDestruct (pk_lend with "Hfields") as "[Hread Hclose]".
    iExists (vi_type info), (vi_offset info), (Some fn), (vi_share info).
    iFrame "Hread". iIntros "Hread". by iApply ("Hrun" with "(Hclose Hread)").
  Qed.
End Loan.
