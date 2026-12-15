From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Indexed Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck GCType InitFrame GenericCode
  GenericWorker GenericDimensions GenericPrefix GenericZero.

Local Open Scope string_scope.

Definition shape_argument l i n : item_arg :=
  if (itemsize l =? 0)%Z then None else Some (i, n).

Lemma shape_count l i n : item_count (shape_argument l i n) = shape l n.
Proof. rewrite /shape /shape_argument. by destruct (itemsize l =? 0)%Z. Qed.

Definition selected_init d h p i l n :=
  let a := shape_argument l i n in
  init_call (init_worker (generic_init d) a) (val_of_loc p) h a.

Section Header.
  Context `{!refinedcG Σ}.

  Lemma wps_worker_header d f h i n bytes prefix p l (P : iProp Σ) Φ :
    val_to_Z i i64 = Some n ->
    worker_ready f h i bytes prefix p -∗
    WP selected_init d h p i l n {{ _, P }} -∗
    (worker_ready f h i bytes prefix p -∗ P -∗ WPs Goto "#5" {{ worker_blocks d f, Φ }}) -∗
    WPs Goto (init_branch l) {{ worker_blocks d f, Φ }}.
  Proof.
    iIntros (Hi) "([%Hargs [Ha Hb]] & Hlen & Hp & %Ho & Ho) Hcall Hnext".
    rewrite /init_branch. iEval (rewrite /selected_init /shape_argument) in "Hcall".
    destruct (itemsize l =? 0)%Z.
    - worker_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply (wp_ptr_local _ _ _ (proj1 Hargs) with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hcall"). iIntros (r) "HP".
      iApply wps_exprs. iApply step_fupd_intro => //. iNext.
      iApply ("Hnext" with "[-HP] HP"). rewrite /worker_ready /worker_input. by iFrame.
    - worker_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply wp_operand. iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wp_ptr_local _ _ _ (proj1 Hargs) with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ (proj2 Hargs) Hi with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hcall"). iIntros (r) "HP".
      iApply wps_exprs. iApply step_fupd_intro => //. iNext.
      iApply ("Hnext" with "[-HP] HP"). rewrite /worker_ready /worker_input. by iFrame.
  Qed.

  Lemma wps_worker_return d f h i n bytes prefix p flags Φ :
    val_to_Z i i64 = Some n -> feature flags 4 = false ->
    worker_ready f h i bytes prefix p -∗ collector_flags h flags -∗
    (collector_flags h flags -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#5" {{ worker_blocks d f, worker_post f Φ }}.
  Proof.
    iIntros (Hi Hinline) "([%Hargs [Ha Hb]] & Hlen & Hp & %Ho & Ho) Hflags Hnext".
    worker_jump. wps_bind.
    iApply (wp_inline_read _ _ _ _ (proj1 Hargs) Hinline with "Ha Hflags").
    iIntros (u Hu) "Ha Hflags". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    worker_jump. worker_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho". iApply wps_return.
    iPoseProof (forget_pointer _ _ Ho with "Ho") as "Ho".
    by iApply (worker_finish _ _ _ _ _ _ _ _ Hi with "[$Ha $Hb] Hlen Hp Ho (Hnext Hflags)").
  Qed.
End Header.
