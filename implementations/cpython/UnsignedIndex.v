From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import TruthOps Probe IndexedCode IndexBounds.

Local Open Scope Z_scope.

(* Read the same eight bytes at the signed and corresponding unsigned
   types. The high-bit case includes the minimum signed value. *)
Lemma unsigned_index_bytes v i :
  val_to_Z v ssize_t = Some i -> val_to_Z v u64 = Some (as_size_t i).
Proof.
  intros Hi. have Hlen : length v = 8%nat by exact (val_to_Z_length _ _ _ Hi).
  rewrite /val_to_Z Hlen bool_decide_true in Hi; last done.
  rewrite /val_to_Z Hlen bool_decide_true; last done.
  destruct (val_to_Z_go v) as [u|] eqn:Hu; last done.
  have Hrange := val_to_Z_go_in_range _ _ Hu.
  rewrite Hlen in Hrange. change (0 <= u < 18446744073709551616) in Hrange.
  change ((if bool_decide (9223372036854775808 <= u)
           then Some (u - 18446744073709551616) else Some u) = Some i) in Hi.
  change (Some u = Some (i mod 18446744073709551616)). f_equal.
  case_bool_decide; inversion Hi; subst.
  - apply Z.mod_unique with (-1); lia.
  - by rewrite Z.mod_small.
Qed.

Lemma index_view_correct v i n :
  val_to_Z v ssize_t = Some i -> n ∈ ssize_t -> 0 <= n ->
  val_to_Z v u64 = Some (as_size_t i) /\
  (as_size_t i < n <-> 0 <= i < n).
Proof.
  intros Hi Hn Hpos. split; first by apply unsigned_index_bytes.
  have Htest := unsigned_valid_index _ _ (val_to_Z_in_range _ _ _ Hi) Hn Hpos.
  have Hlimit : as_size_t n = n.
  { destruct Hn as [_ Hmax]. change (n <= 9223372036854775807) in Hmax.
    change (n mod 18446744073709551616 = n). apply Z.mod_small. lia. }
  by rewrite Hlimit in Htest.
Qed.

Section Unsigned.
  Context `{!refinedcG Σ}.

  Lemma wp_unsigned_index api :
    fntbl_entry api impl_snakeeyes_unsigned_index -∗ □ ∀ i, valid_index_at api i.
  Proof.
    iIntros "#Hfn !>" (i). iIntros "!>" (iv nv n Hi Hn Hn0). iIntros "!>" (Φ) "_ HΦ".
    destruct (index_view_correct iv i n Hi (val_to_Z_in_range _ _ _ Hn) Hn0) as [Hu Htest].
    iApply (wp_call (val_of_loc api) [iv; nv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|it_layout ssize_t| ∗ b ↦|it_layout ssize_t| ∗ Φ v)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & HΦ)". by iFrame. }
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
      iApply wp_cast_loc; first apply val_to_of_loc. iNext. wp_bind.
      iApply (wp_int_local _ u64 _ _ _ Ha Hu with "Ha"). iIntros "Ha". wp_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hn with "Hb"). iIntros "Hb". wp_bind.
      iApply (wp_integer_cast _ _ n); [done|by eapply nonnegative_size_t|].
      iIntros (s Hs). iApply (wp_order _ _ u64 (as_size_t i) n false); [done|done|]. iNext.
      iApply wps_return.
      iSplitL "Ha"; first by iApply (forget_int _ _ _ _ Ha Hi with "Ha").
      iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hn with "Hb").
      iApply ("HΦ" with "[] []"); last done. iPureIntro.
      rewrite i2v_bool_Some /in_range. do 2 f_equal. by apply bool_decide_ext.
  Qed.
End Unsigned.
