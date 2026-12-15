From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Probe LongHashCode IndexBounds UnsignedIndex.

Local Open Scope Z_scope.

(* Complement of negative_cast_unavailable. The original unsigned to
   signed cast also gets stuck on words with their top bit set. *)
Lemma high_cast_unavailable σ v x result :
  val_to_Z v u64 = Some x -> 2^63 <= x ->
  ~ eval_un_op (CastOp (IntOp i64)) (IntOp u64) σ v result.
Proof.
  intros Hv Hx. inversion 1; simplify_eq.
  revert select (val_of_Z _ _ _ = _).
  intros Hcast. apply val_of_Z_in_range in Hcast.
  destruct Hcast as [_ Hhi]. change (x <= 9223372036854775807) in Hhi. lia.
Qed.

Lemma signed_hash_decode n :
  n ∈ i64 ->
  (if bool_decide (2^63 <= as_size_t n)
   then as_size_t n - 2^64 else as_size_t n) = n.
Proof.
  intros Hn. change (-9223372036854775808 <= n <= 9223372036854775807) in Hn.
  rewrite /as_size_t. change (max_int u64 + 1) with (2^64).
  destruct (decide (0 <= n)).
  - rewrite Z.mod_small; last lia. case_bool_decide; lia.
  - have Hmod : n mod 2^64 = n + 2^64.
    { symmetry. apply Z.mod_unique with (-1); lia. }
    rewrite Hmod. case_bool_decide; lia.
Qed.

Lemma hash_error_word n :
  n ∈ i64 -> (as_size_t n = 18446744073709551615 <-> n = -1).
Proof.
  intros Hn. split; last by intros ->.
  intros Hx. have H := signed_hash_decode _ Hn. by rewrite Hx in H.
Qed.

Lemma hash_product_word x s :
  (x * as_size_t s) mod int_modulus u64 = as_size_t (x * s).
Proof. unfold as_size_t. apply Z.mul_mod_idemp_r. done. Qed.

Lemma signed_hash_bytes v n :
  n ∈ i64 -> val_to_Z v u64 = Some (as_size_t n) -> val_to_Z v i64 = Some n.
Proof.
  intros Hn Hv. have Hlen : length v = 8%nat by exact (val_to_Z_length _ _ _ Hv).
  rewrite /val_to_Z Hlen bool_decide_true in Hv; last done.
  rewrite /val_to_Z Hlen bool_decide_true; last done.
  destruct (val_to_Z_go v) as [u|]; last done.
  change (Some u = Some (as_size_t n)) in Hv. injection Hv as ->.
  have H := signed_hash_decode _ Hn.
  change ((if bool_decide (2^63 <= as_size_t n)
           then Some (as_size_t n - 2^64) else Some (as_size_t n)) = Some n).
  case_bool_decide; by rewrite H.
Qed.

Definition word_view (source dest : int_type) : function := {|
  f_args := [("x", it_layout source)] ;
  f_local_vars := [] ;
  f_init := "#0" ;
  f_code := (<["#0" :=
    Return (use{IntOp dest} (UnOp (CastOp PtrOp) PtrOp (&("x"))))
    ]> $∅)%E
|}.

Section Bits.
  Context `{!refinedcG Σ}.

  (* Both inserted helpers return their argument's original bytes. *)
  Lemma wp_word_view api source dest v n m (Φ : val -> iProp Σ) :
    it_layout source = it_layout dest ->
    val_to_Z v source = Some n -> val_to_Z v dest = Some m ->
    fntbl_entry api (word_view source dest) -∗
    Φ v -∗ WP Call (Val api) [Val v] {{ r, Φ r }}.
  Proof.
    intros Hsame Hsrc Hdst. iIntros "#Hfn HΦ".
    iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hsrc)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ r, (a ↦|it_layout source| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "[Ha HΦ]". by iFrame. }
      iApply wps_goto; [reflexivity|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. wp_bind.
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      have Had : a `has_layout_loc` it_layout dest by rewrite -Hsame.
      iApply (wp_int_local _ _ _ _ _ Had Hdst with "Ha"). iIntros "Ha".
      iApply wps_return. iSplitL "Ha"; last done.
      by iApply (forget_int _ _ _ _ Ha Hsrc with "Ha").
  Qed.

  Lemma wp_snakeeyes_signed api v n (Φ : val -> iProp Σ) :
    n ∈ i64 -> val_to_Z v u64 = Some (as_size_t n) ->
    fntbl_entry api impl_snakeeyes_signed -∗
    (⌜val_to_Z v i64 = Some n⌝ -∗ Φ v) -∗ WP Call (Val api) [Val v] {{ r, Φ r }}.
  Proof.
    intros Hn Hv. have Hd := signed_hash_bytes _ _ Hn Hv.
    iIntros "#Hfn HΦ". iApply (wp_word_view _ u64 i64 _ _ _ _ eq_refl Hv Hd with "Hfn").
    by iApply "HΦ".
  Qed.

  Lemma wp_snakeeyes_word api v n (Φ : val -> iProp Σ) :
    val_to_Z v i64 = Some n ->
    fntbl_entry api impl_snakeeyes_word -∗
    (⌜val_to_Z v u64 = Some (as_size_t n)⌝ -∗ Φ v) -∗
    WP Call (Val api) [Val v] {{ r, Φ r }}.
  Proof.
    intros Hv. have Hd := unsigned_index_bytes _ _ Hv.
    iIntros "#Hfn HΦ". iApply (wp_word_view _ i64 u64 _ _ _ _ eq_refl Hv Hd with "Hfn").
    by iApply "HΦ".
  Qed.
End Bits.
