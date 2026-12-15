From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields ReferenceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Py_INCREF adds in the low uint32_t of the reference count. A carry
   suppresses the store, so the saturated count remains unchanged. *)
Definition low_increment (n : Z) := (n + 1) mod int_modulus u32.
Definition incremented (n : Z) := Z.min (n + 1) (max_int u32).

Lemma low_increment_spec n :
  n ∈ u32 ->
  (low_increment n = 0 /\ n = max_int u32 /\ incremented n = n) \/
  (low_increment n <> 0 /\ incremented n = low_increment n).
Proof.
  intros [Hlo Hhi]. change (0 <= n) in Hlo. change (n <= 4294967295) in Hhi.
  destruct (decide (n = max_int u32)) as [->|Hne]; first by left.
  change (n <> 4294967295) in Hne. right.
  rewrite /low_increment /incremented.
  change (int_modulus u32) with 4294967296. change (max_int u32) with 4294967295.
  rewrite Z.mod_small; lia.
Qed.

Lemma refcount_layout :
  ly_size struct__object = 16%nat /\
  offset_of (sl_members struct__object) "ob_refcnt_split" = Some 0%nat /\
  offset_of (sl_members struct__object) "ob_type" = Some 8%nat /\
  ly_size (it_layout u32) = 4%nat.
Proof. done. Qed.

Definition low_word p := ((p at{struct__object}ₗ "ob_refcnt_split") offset{it_layout u32}ₗ 0).

Definition low_word_expr (a : loc) :=
  (((!{PtrOp} (Val a)) at{struct__object} "ob_refcnt_split")
    at_offset{it_layout u32, PtrOp, IntOp i32} (i2v 0 i32))%E.

Section LowWord.
  Context `{!refinedcG Σ}.

  (* This form of the unsigned add lifting rule also covers wraparound.
     The arithmetic result is reduced modulo 2^32 by ArithOpII. *)
  Lemma wp_low_increment v one n (Φ : val -> iProp Σ) :
    val_to_Z v u32 = Some n -> val_to_Z one u32 = Some 1 ->
    (∀ r, ⌜val_to_Z r u32 = Some (low_increment n)⌝ -∗ Φ r) -∗
    WP BinOp AddOp (IntOp u32) (IntOp u32) (Val v) (Val one) {{ Φ }}.
  Proof.
    iIntros (Hv Hone) "HΦ".
    have Hrange : low_increment n ∈ u32 by apply int_modulus_mod_in_range.
    destruct (val_of_Z_is_Some None _ _ Hrange) as [r Hr].
    iApply (wp_binop_det_pure r); last first.
    { iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z. }
    intros σ result. split.
    - inversion 1; simplify_eq/=. by rewrite /low_increment in Hr; congruence.
    - intros ->. eapply ArithOpII; [|exact Hv|exact Hone|exact Hr]. done.
  Qed.

  (* Immortal objects can share the saturated word read-only. Every
     smaller count requires write permission to the low four bytes. *)
  Definition low_count p n : iProp Σ :=
    (loc_in_bounds p (ly_size struct__object) ∗
      ⌜has_layout_loc (low_word p) (it_layout u32)⌝ ∗
      ∃ v q, ⌜val_to_Z v u32 = Some n /\ (n = max_int u32 \/ q = 1%Qp)⌝ ∗
        low_word p ↦{q} v)%I.

  Lemma low_bound p :
    loc_in_bounds p (ly_size struct__object) -∗ loc_in_bounds (low_word p) 0.
  Proof.
    iIntros "#Hp". rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
    iApply (loc_in_bounds_shorten with "Hp"). lia.
  Qed.

  Lemma read_low_word_address a p :
    has_layout_loc a void* -> loc_in_bounds p (ly_size struct__object) -∗
    reads_ptr (a ↦ val_of_loc p) (low_word_expr a) (low_word p).
  Proof.
    intros Ha. iIntros "#Hp !>" (Φ) "Ha HΦ".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iDestruct (low_bound with "Hp") as "#Hlow".
    rewrite /low_word_expr. wp_bind.
    iApply ("Hlocal" with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member with "Hp"); [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_ptr_offset with "Hlow"); [apply val_to_of_loc|done|]. iNext.
    by iApply "HΦ".
  Qed.

  Lemma wp_low_read a p n (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗ low_count p n -∗
    (∀ v, ⌜val_to_Z v u32 = Some n⌝ -∗ a ↦ val_of_loc p -∗ low_count p n -∗ Φ v) -∗
    WP (use{IntOp u32} (low_word_expr a))%E {{ Φ }}.
  Proof.
    intros Ha. iIntros "Ha (#Hp & %Hlayout & Hcell) HΦ".
    iDestruct "Hcell" as (v q [Hv Hq]) "Hcell".
    iPoseProof (read_low_word_address a p Ha with "Hp") as "#Haddr". wp_bind.
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hcell". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("HΦ" with "[] Ha [Hcell]"); first done.
    iFrame "Hp". iSplit; first done. iExists v, q. by iFrame.
  Qed.

  Lemma wps_low_store a p n r n' s blocks Φ :
    has_layout_loc a void* -> n <> max_int u32 -> val_to_Z r u32 = Some n' ->
    a ↦ val_of_loc p -∗ low_count p n -∗
    (a ↦ val_of_loc p -∗ low_count p n' -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (low_word_expr a <-{IntOp u32} Val r; s) {{ blocks, Φ }}.
  Proof.
    intros Ha Hlt Hr. iIntros "Ha (#Hp & %Hlayout & Hcell) Hs".
    iDestruct "Hcell" as (v q [Hv Hq]) "Hcell".
    destruct Hq as [Heq| ->]; first contradiction.
    iPoseProof (read_low_word_address a p Ha with "Hp") as "#Haddr". wps_bind.
    iApply ("Haddr" with "Ha"). iIntros "Ha".
    iPoseProof (forget_int _ _ _ _ Hlayout Hv with "Hcell") as "Hcell".
    iApply (wps_store _ _ _ (IntOp u32) with "Hcell"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (_) "Hcell". iApply ("Hs" with "Ha [Hcell]").
    iFrame "Hp". iSplit; first done. iExists r, 1%Qp. iFrame. iPureIntro. naive_solver.
  Qed.
End LowWord.

Definition increment_blocks (a next cur : loc) :=
  subst_stmt [("op", val_of_loc a); ("new_refcnt", val_of_loc next);
    ("cur_refcnt", val_of_loc cur)] <$> f_code impl_Py_INCREF.

Local Ltac increment_jump :=
  iApply wps_goto; [by rewrite /increment_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Increment.
  Context `{!refinedcG Σ}.

  Lemma wp_Py_INCREF api p n :
    fntbl_entry api impl_Py_INCREF -∗ low_count p n -∗
    WP call_ptr api p {{ _, low_count p (incremented n) }}.
  Proof.
    iIntros "Hfn Hcount".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|next [|cur [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hnext & Hcur & _)".
      iExists (λ _, (a ↦|void*| ∗ next ↦|it_layout u32| ∗ cur ↦|it_layout u32| ∗
        low_count p (incremented n))%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hnext & Hcur & Hcount)". by iFrame. }
      fold (increment_blocks a next cur). increment_jump. wps_bind.
      iApply (wp_low_read a p n _ Ha with "Ha Hcount"). iIntros (v Hv) "Ha Hcount".
      iApply (wps_store _ _ _ (IntOp u32) with "Hcur"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hcur) "Hcur". wps_bind. wp_bind.
      iApply (wp_int_local _ _ _ _ _ Hcur Hv with "Hcur"). iIntros "Hcur". wp_bind.
      iApply (wp_cast_int _ _ (i2v 1 u32) 1); [done|done|]. iNext.
      iApply (wp_low_increment _ _ n); [done|done|]. iIntros (r Hr).
      iApply (wps_store _ _ _ (IntOp u32) with "Hnext"); first exact (val_to_Z_length _ _ _ Hr).
      iIntros (Hnext) "Hnext". wps_bind. wp_bind.
      iApply (wp_int_local _ _ _ _ _ Hnext Hr with "Hnext"). iIntros "Hnext". wp_bind.
      iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ (low_increment n) 0); [done|done|]. iNext.
      iApply wps_if; first apply i2v_bool_Some.
      iPoseProof (forget_int _ _ _ _ Hcur Hv with "Hcur") as "Hcur".
      destruct (low_increment_spec n (val_to_Z_in_range _ _ _ Hv)) as
        [(Hzero & _ & Hsat)|[Hnz Hinc]].
      + rewrite (bool_decide_true _ Hzero) Hsat. increment_jump.
        iApply wps_return. iFrame "Hcur Hcount". iSplitL "Ha".
        * by iApply (forget_pointer with "Ha").
        * by iApply (forget_int _ _ _ _ Hnext Hr with "Hnext").
      + rewrite (bool_decide_false _ Hnz) Hinc. increment_jump. increment_jump.
        wps_bind. iApply (wp_int_local _ _ _ _ _ Hnext Hr with "Hnext"). iIntros "Hnext".
        iApply (wps_low_store a p n _ _ _ _ _ Ha
          ltac:(intros Heq; apply Hnz; by rewrite Heq) Hr with "Ha Hcount").
        iIntros "Ha Hcount". iApply wps_return. iFrame "Hcur Hcount". iSplitL "Ha".
        * by iApply (forget_pointer with "Ha").
        * by iApply (forget_int _ _ _ _ Hnext Hr with "Hnext").
  Qed.
End Increment.
