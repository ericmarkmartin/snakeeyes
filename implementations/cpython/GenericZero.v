From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.CAPI Require Import Stack Branch Memory.
From SnakeEyes.CPython Require Import Fields TruthOps SequenceCheck GenericCode
  GenericSize GenericWorker GenericPrefix.

Local Open Scope string_scope.

Definition zero_array bytes := replicate (Z.to_nat bytes) zero_byte.
Definition init_branch l := if (itemsize l =? 0)%Z then "#9" else "#10".

Section Zero.
  Context `{!refinedcG Σ}.

  (* The memset call has a zero byte argument and its result is
     discarded. The allocator ticket never enters libc. *)
  Definition zero_block (api : loc) : iProp Σ :=
    (□ ∀ p v data, ⌜val_to_Z v u64 = Some (Z.of_nat (length data))⌝ -∗
      p ↦ data -∗ WP Call (Val api) [Val p; Val (i2v 0 i32); Val v]
        {{ _, p ↦ replicate (length data) zero_byte }})%I.

  Lemma wps_worker_zero d f h i bytes prefix p l data Φ :
    Z.of_nat (length data) = bytes ->
    zero_block (zero_memory d) -∗ worker_ready f h i bytes prefix p -∗
    instance_extent h l -∗ p ↦ data -∗
    (worker_ready f h i bytes prefix p -∗ instance_extent h l -∗ p ↦ zero_array bytes -∗
      WPs Goto (init_branch l) {{ worker_blocks d f, Φ }}) -∗
    WPs Goto "#4" {{ worker_blocks d f, Φ }}.
  Proof.
    iIntros (Hlen) "#Hmemset ([%Hargs [Ha Hb]] & Hlen & Hp & %Ho & Ho)
      [Hbasic Hitems] Hdata Hnext".
    iDestruct "Hlen" as (v u (Hs & Hv & Hk & Hu)) "[Hs Hk]".
    worker_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
    iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hs Hv with "Hs"). iIntros "Hs".
    iPoseProof ("Hmemset" $! p v data with "[] Hdata") as "Hcall"; first by rewrite Hlen.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hdata".
    iApply wps_exprs. iApply step_fupd_intro => //. iNext.
    wps_bind. iApply wp_left_operand.
    iPoseProof (read_local _ h (proj1 Hargs)) as "#Hlocal".
    iApply (read_int_field _ _ _ struct__typeobject "tp_itemsize" i64 (itemsize l) _
      ltac:(by eexists) with "Hlocal Ha Hitems"). iIntros (size Hsize) "Ha Hitems".
    iApply wp_right_operand. iApply (wp_integer_cast _ _ 0); [done|done|]. iIntros (z Hz).
    iApply (wp_int_eq _ _ _ _ _ _ Hsize Hz). iNext.
    iSpecialize ("Hnext" with "[Ha Hb Hp Ho Hs Hk] [$Hbasic $Hitems] [Hdata]").
    { rewrite /worker_ready. iFrame "Hp Ho". iSplitL "Ha Hb"; first by iFrame.
      iSplit; last done. iExists v, u. by iFrame. }
    { rewrite /zero_array -Hlen Nat2Z.id. done. }
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (itemsize l = 0)))); first apply i2v_bool_Some.
    rewrite /init_branch. destruct (itemsize l =? 0)%Z eqn:Hfixed.
    - apply Z.eqb_eq in Hfixed. by rewrite (bool_decide_true (itemsize l = 0)).
    - apply Z.eqb_neq in Hfixed. by rewrite (bool_decide_false (itemsize l = 0)).
  Qed.
End Zero.
