From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Stack Ssize BufferLayout.
From SnakeEyes.CPython Require Import Fields.

Local Open Scope Z_scope.

Definition axis_start order n := if Z.eqb order f_order then 0 else Z.of_nat n - 1.
Definition axis_step order := if Z.eqb order f_order then 1 else -1.
Definition axis_address (p : loc) (i : Z) := p offset{it_layout i64}ₗ i.

Lemma axis_succ p i : axis_address p (i + 1) = (axis_address p i +ₗ 8).
Proof. rewrite /axis_address -offset_loc_offset_loc. done. Qed.

Lemma fastest_length order xs : length (fastest order xs) = length xs.
Proof. rewrite /fastest. destruct (Z.eqb order f_order); [done|apply length_rev]. Qed.

Section Vectors.
  Context `{!refinedcG Σ}.

  Definition axis_number (q : Qp) (p : loc) n : iProp Σ :=
    (loc_in_bounds p 0 ∗ ∃ v, ⌜has_layout_loc p (it_layout i64) ∧ val_to_Z v i64 = Some n⌝ ∗
      p ↦{q} v)%I.

  Definition axis_space (p : loc) (_ : Z) : iProp Σ :=
    (loc_in_bounds p 0 ∗ p ↦|it_layout i64|)%I.

  (* Keep the same base address while traversing the descriptor in
     either order. Only the array indices change. *)
  Fixpoint axis_vector (field : loc -> Z -> iProp Σ) p i step xs : iProp Σ :=
    match xs with
    | [] => emp
    | x :: tail => field (axis_address p i) x ∗ axis_vector field p (i + step) step tail
    end%I.

  Lemma axis_app field p i step xs ys :
    axis_vector field p i step (xs ++ ys) ⊣⊢
      axis_vector field p i step xs ∗
      axis_vector field p (i + step * Z.of_nat (length xs)) step ys.
  Proof.
    revert i. induction xs as [|x xs IH]; intros i.
    - rewrite length_nil Z.mul_0_r Z.add_0_r /= left_id. done.
    - rewrite length_cons Nat2Z.inj_succ /= IH assoc.
      replace (i + step + step * Z.of_nat (length xs)) with
        (i + step * Z.succ (Z.of_nat (length xs))) by ring. done.
  Qed.

  Lemma axis_reverse field p i xs :
    axis_vector field p i 1 xs ⊣⊢
      axis_vector field p (i + Z.of_nat (length xs) - 1) (-1) (rev xs).
  Proof.
    revert i. induction xs as [|x xs IH]; intros i; first done.
    rewrite length_cons Nat2Z.inj_succ /= axis_app length_rev.
    replace (i + Z.succ (Z.of_nat (length xs)) - 1 + -1 * Z.of_nat (length xs)) with i by ring.
    rewrite /= right_id comm IH.
    replace (i + Z.succ (Z.of_nat (length xs)) - 1) with
      (i + 1 + Z.of_nat (length xs) - 1) by ring. done.
  Qed.

  Lemma axis_order field p order xs :
    axis_vector field p 0 1 xs ⊣⊢
      axis_vector field p (axis_start order (length xs)) (axis_step order) (fastest order xs).
  Proof.
    rewrite /axis_start /axis_step /fastest. destruct (Z.eqb order f_order); first done.
    apply axis_reverse.
  Qed.

  Lemma open_numbers q p i xs :
    numbers q (axis_address p i) xs -∗
    axis_vector (axis_number q) p i 1 xs ∗
    (axis_vector (axis_number q) p i 1 xs -∗ numbers q (axis_address p i) xs).
  Proof.
    revert i. induction xs as [|x xs IH]; intros i.
    - by iIntros "_".
    - rewrite /= -axis_succ. iIntros "(#Hbounds & Hx & Hrest)".
      iDestruct (IH (i + 1) with "Hrest") as "[Hxs Hclose]".
      iSplitL "Hx Hxs".
      + iFrame "Hx Hxs". iApply (loc_in_bounds_shorten with "Hbounds"). lia.
      + iIntros "[[_ Hx] Hxs]". iFrame "Hbounds Hx".
        by iApply ("Hclose" with "Hxs").
  Qed.

  Lemma open_number_space p i xs ys :
    length xs = length ys ->
    number_space (axis_address p i) (length xs) -∗
    axis_vector axis_space p i 1 xs ∗
    (axis_vector (axis_number 1) p i 1 ys -∗ numbers 1 (axis_address p i) ys).
  Proof.
    revert i ys. induction xs as [|x xs IH]; intros i [|y ys] Hlength; try discriminate.
    - by iIntros "_".
    - rewrite /= -axis_succ. iIntros "(#Hbounds & Hx & Hrest)".
      iDestruct (IH (i + 1) ys ltac:(by injection Hlength) with "Hrest") as "[Hxs Hclose]".
      iSplitL "Hx Hxs".
      + iFrame "Hx Hxs". iApply (loc_in_bounds_shorten with "Hbounds"). lia.
      + iIntros "[[_ Hy] Hys]". iFrame "Hy". iSplit.
        { iApply (loc_in_bounds_shorten with "Hbounds"). simpl in Hlength. lia. }
        by iApply ("Hclose" with "Hys").
  Qed.

  Lemma fill_vectors q p r order width axes :
    let i := axis_start order (length axes) in
    let step := axis_step order in
    let xs := fastest order axes in
    numbers q p axes -∗ number_space r (length axes) -∗
    axis_vector (axis_number q) p i step xs ∗ axis_vector axis_space r i step xs ∗
    (axis_vector (axis_number q) p i step xs -∗
     axis_vector (axis_number 1) r i step (forward width xs) -∗
     numbers q p axes ∗ numbers 1 r (fill order width axes)).
  Proof.
    intros i step xs. iIntros "Hread Hwrite".
    iDestruct (open_numbers q p 0 axes with "[Hread]") as "[Hread Hback]".
    { by rewrite /axis_address offset_loc_0. }
    iDestruct (open_number_space r 0 axes (fill order width axes) ltac:(by rewrite fill_dimensions)
      with "[Hwrite]") as "[Hwrite Hdone]".
    { by rewrite /axis_address offset_loc_0. }
    rewrite !(axis_order _ _ order) fill_dimensions /fill fastest_twice.
    iFrame "Hread Hwrite". iIntros "Ha Hb".
    iPoseProof ("Hback" with "Ha") as "Ha". iPoseProof ("Hdone" with "Hb") as "Hb".
    by rewrite /axis_address !offset_loc_0; iFrame.
  Qed.

  Definition axis_offset e (k : loc) :=
    (e at_offset{it_layout i64, PtrOp, IntOp i32} (use{IntOp i32} (Val k)))%E.

  Lemma wp_axis_address P e p k kv i (Φ : val -> iProp Σ) :
    has_layout_loc k (it_layout i32) -> val_to_Z kv i32 = Some i ->
    reads_ptr P e p -∗ loc_in_bounds (axis_address p i) 0 -∗ k ↦ kv -∗ P -∗
    (k ↦ kv -∗ P -∗ Φ (val_of_loc (axis_address p i))) -∗
    WP axis_offset e k {{ Φ }}.
  Proof.
    iIntros (Hk Hkv) "#Harray #Hbounds Hk HP HΦ". rewrite /axis_offset. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hk Hkv with "Hk"). iIntros "Hk". wp_bind.
    iApply ("Harray" with "HP"). iIntros "HP".
    iApply (wp_ptr_offset with "Hbounds"); [apply val_to_of_loc|done|]. iNext.
    by iApply ("HΦ" with "Hk HP").
  Qed.

  Lemma wp_axis_read P e p k kv i q n (Φ : val -> iProp Σ) :
    has_layout_loc k (it_layout i32) -> val_to_Z kv i32 = Some i ->
    reads_ptr P e p -∗ k ↦ kv -∗ P -∗ axis_number q (axis_address p i) n -∗
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ k ↦ kv -∗ P -∗
       axis_number q (axis_address p i) n -∗ Φ v) -∗
    WP (use{IntOp i64} (axis_offset e k))%E {{ Φ }}.
  Proof.
    iIntros (Hk Hkv) "#Harray Hk HP [#Hbounds Hcell] HΦ".
    iDestruct "Hcell" as (v [Hl Hv]) "Hcell". wp_bind.
    iApply (wp_axis_address _ _ _ _ _ _ _ Hk Hkv with "Harray Hbounds Hk HP").
    iIntros "Hk HP".
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hcell". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply ("HΦ" with "[] Hk HP [$Hbounds Hcell]"); first done.
    iExists v. by iFrame.
  Qed.
End Vectors.
