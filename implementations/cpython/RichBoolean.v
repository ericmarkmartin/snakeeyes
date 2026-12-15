From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls Operators OperatorPhase.
From SnakeEyes.CAPI Require Import Unary Branch Stack Reference.
From SnakeEyes.CPython Require Import Fields TruthDispatch CompareIdentity RichFrame RichModel
  RichTypes RichAttempt.

Local Open Scope string_scope.

Definition rd_bool env (b : bool) := if b then rd_true env else rd_false env.
Definition rd_test (eq : bool) same := if eq then same else negb same.
Definition rd_bool_cond f (eq : bool) :=
  (BinOp (if eq then EqOp i32 else NeOp i32) PtrOp PtrOp
      (use{PtrOp} (Val (rd_left f)))%E (use{PtrOp} (Val (rd_right f)))%E).
Definition rd_bool_expr env f (eq : bool) :=
  IfE (IntOp i32) (rd_bool_cond f eq)
    (UnOp (CastOp PtrOp) PtrOp (Val (rd_true env)))
    (UnOp (CastOp PtrOp) PtrOp (Val (rd_false env))).
Definition rd_bool_label (eq : bool) := if eq then "#5" else "#6".

Section Fallback.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Local Notation pair := (rd_pair runtime receiver).

  Definition rd_retain_spec : iProp Σ :=
    (□ ∀ b w, runtime w None -∗ WP call_ptr (rd_retain env) (rd_bool env b) {{ v,
      optional_ref owned (Some (truth_object model b)) v ∗ runtime w None }})%I.

  Lemma wp_rd_bool_expr f eq p q x y w (Φ : val -> iProp Σ) :
    rd_layout f -> compare_identity model runtime receiver -∗
    rd_left f ↦ val_of_loc p -∗ rd_right f ↦ val_of_loc q -∗ pair p q x y w -∗
    (rd_left f ↦ val_of_loc p -∗ rd_right f ↦ val_of_loc q -∗ pair p q x y w -∗
      Φ (val_of_loc (rd_bool env (rd_test eq (identical model x y))))) -∗
    WP rd_bool_expr env f eq {{ Φ }}.
  Proof.
    iIntros ((_ & Ha & Hb & _)) "#Hid Ha Hb HP Hnext".
    iDestruct ("Hid" $! p q x y w) as "(#Hvp & #Hvq & Heq)".
    iDestruct ("Heq" with "HP") as %Heq.
    iAssert (loc_in_bounds p 0) as "#Hbp". { iDestruct ("Hvp" with "HP") as "[$ _]". }
    iAssert (loc_in_bounds q 0) as "#Hbq". { iDestruct ("Hvq" with "HP") as "[$ _]". }
    rewrite /rd_bool_expr. wp_bind. rewrite /rd_bool_cond. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply wp_right_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop _ _ _ _ _ p q (rd_test eq (identical model x y)) i32 with "Hbp Hbq");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    { rewrite Heq. by destruct eq; rewrite /rd_test ?negb_bool_decide_eq. }
    iSplit. { iDestruct ("Hvp" with "HP") as "[_ $]". }
    iSplit. { iDestruct ("Hvq" with "HP") as "[_ $]". }
    iNext. iApply wp_if_int; first apply i2v_bool_Some.
    destruct (rd_test eq (identical model x y)).
    all: iApply wp_cast_loc; first apply val_to_of_loc.
    all: iNext; by iApply ("Hnext" with "Ha Hb HP").
  Qed.

  Lemma wps_rd_boolean f t p q i op seen x y w eq :
    rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    identity_result model op x y = Some (rd_test eq (identical model x y)) ->
    compare_identity model runtime receiver -∗ rd_retain_spec -∗
    rd_idle f t p q i seen -∗ pair p q x y w -∗
    WPs Goto (rd_bool_label eq) {{ rd_blocks env f,
      rd_post f (rd_answer runtime receiver owned p q x y (rd_run model op x y [] w)) }}.
  Proof.
    iIntros (Hl Hi Hidentity) "#Hid #Hretain ((Ht & Ha & Hb & Hi) & Hr & Hc & Hf) HP".
    iApply (wps_goto _ _ _ (Val (rd_res f) <-{PtrOp} rd_bool_expr env f eq; Goto "#4")%E);
      first by destruct eq.
    iNext. wps_bind. iApply (wp_rd_bool_expr _ _ _ _ _ _ _ _ Hl with "Hid Ha Hb HP").
    iIntros "Ha Hb (Hp & Hq & Hw)".
    set answer := rd_test eq (identical model x y).
    iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
    iIntros (Hr) "Hr". rich_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ (rd_bool env answer) Hr) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "Hr"). iIntros "Hr".
    iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr".
    iPoseProof (rd_close f t p q i op seen Hl Hi with "[$Ht $Ha $Hb $Hi $Hr $Hc $Hf]") as "Hstack".
    iApply (wp_wand with "(Hretain Hw)"). iIntros (v) "[Hresult Hw]".
    iApply wps_return. iFrame "Hstack Hp Hq". iExists (Returned (truth_object model answer)), w.
    iSplit; last by iFrame. iPureIntro. apply phase_empty. by rewrite /Calls.fallback Hidentity.
  Qed.
End Fallback.
