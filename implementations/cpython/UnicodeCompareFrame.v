From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import NamedLocals ReserveCells UnicodeComparePlan.

Local Open Scope string_scope.
Local Open Scope list_scope.

Definition uo_blocks e a b f := named_blocks (uo_body e) "str1" "str2" a b f.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition uo_free f branch := named_cells f (uo_case_slots branch).
  Definition uo_pool f := ([∗ list] branch ∈ uo_cases, uo_free f branch)%I.
  Definition uo_stack f := (named_cells f uo_common_slots ∗ uo_pool f)%I.

  Lemma uo_flatten f cases :
    named_cells f (flat_map uo_case_slots cases) ⊣⊢
    [∗ list] branch ∈ cases, uo_free f branch.
  Proof.
    induction cases as [|k cases IH]; first done.
    cbn [flat_map].
    rewrite /named_cells big_sepL_app big_sepL_cons. by rewrite /named_cells in IH; rewrite IH.
  Qed.

  Lemma uo_allocate f e : named_cells f (f_local_vars (uo_body e)) ⊣⊢ uo_stack f.
  Proof.
    rewrite (named_cells_permute _ _ _ (uo_order e)) /uo_stack /uo_pool -uo_flatten.
    by rewrite /uo_layout /named_cells big_sepL_app.
  Qed.

  (* A single arm of the double switch uses its own five mutable
     locals or the scalar result of one library call. *)
  Lemma uo_pick f branch :
    uo_pool f -∗ uo_free f branch ∗ (uo_free f branch -∗ uo_pool f).
  Proof.
    have Hin : branch ∈ uo_cases.
    { destruct branch as [| |[]]; rewrite /uo_cases; repeat (first [left; reflexivity|right]). }
    by iApply (big_sepL_elem_of_acc _ _ _ Hin).
  Qed.

  Definition uo_post a b f Φ v :=
    (a ↦|void*| ∗ b ↦|void*| ∗ uo_stack f ∗ Φ v)%I.

  Lemma wp_uo_frame api e p q Φ :
    fntbl_entry api (uo_body e) -∗
    (∀ a b f, pointer_word a p -∗ pointer_word b q -∗ uo_stack f -∗
       WPs Goto "#0" {{ uo_blocks e a b f, uo_post a b f Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hnext".
    iApply (wp_named_pair _ "str1" "str2" with "Hapi"); [done|apply uo_unique|].
    iIntros (a b f Ha Hb) "Ha Hb Hstack".
    iEval (rewrite uo_allocate) in "Hstack".
    iPoseProof ("Hnext" $! a b f with "[$Ha] [$Hb] Hstack") as "Hrun"; [done|done|].
    iApply (wps_wand with "Hrun"). iIntros (v) "(Ha & Hb & Hstack & Hout)".
    rewrite uo_allocate. by iFrame.
  Qed.
End Frame.
