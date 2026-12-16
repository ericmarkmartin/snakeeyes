From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import CString.

Local Open Scope Z_scope.

Lemma same_octets (xs ys : list byte) :
  byte_val <$> xs = byte_val <$> ys -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Heq; try done.
  injection Heq as Hxy Htail. f_equal; [by apply byte_eq|by apply IH].
Qed.

Section Input.
  Context `{!refinedcG Σ}.

  Lemma input_nonnegative p data :
    byte_buffer p data -∗ ⌜Forall (λ b, 0 ≤ b) data⌝.
  Proof.
    iIntros "(%bytes & %Hdata & _)". destruct Hdata as [_ <-]. iPureIntro.
    induction bytes as [|b bytes IH]; constructor; last done. have := byte_constr b. lia.
  Qed.

  Lemma input_test p data :
    byte_buffer p data -∗ ⌜p ≠ NULL_loc⌝ ∗ loc_in_bounds p 0.
  Proof.
    iIntros "(%bytes & %Hdata & Hp)". destruct Hdata as [Hnz _]. iSplit.
    - by iPureIntro; intros ->.
    - by iApply (heap_mapsto_loc_in_bounds_0 with "Hp").
  Qed.

  (* The terminator stays in the caller's frame while the worker has
     access to precisely the preceding bytes. Reassembly uses equality
     of the bytes, including the empty prefix case. *)
  Lemma terminated_input p data :
    cstring p data -∗ byte_buffer p data ∗ (byte_buffer p data -∗ cstring p data).
  Proof.
    iIntros "(%bs & %Hdata & Hp)". destruct Hdata as (Hnz & Hdata & Hnozero).
    iEval (rewrite fmap_app heap_mapsto_app) in "Hp". iDestruct "Hp" as "[Hdata Hlast]".
    iSplitL "Hdata"; first by iExists bs; iFrame.
    iIntros "(%cs & %Hcs & Hdata)".
    have -> : cs = bs by apply same_octets; rewrite Hdata; exact (proj2 Hcs).
    iExists bs. rewrite fmap_app heap_mapsto_app. by iFrame.
  Qed.

  (* Caesium permits allocations longer than PY_SSIZE_T_MAX. The full
     C string always fits size_t and can still take the overflow branch. *)
  Lemma cstring_size_t p data :
    cstring p data -∗ ⌜character_count data ∈ u64⌝.
  Proof.
    iIntros "(%bs & %Hdata & Hp)". destruct Hdata as (_ & <- & _).
    iDestruct (heap_mapsto_loc_in_bounds with "Hp") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo Hhi].
    iPureIntro. rewrite /character_count length_fmap.
    rewrite length_fmap length_app /= in Hhi.
    change (1 ≤ p.2) in Hlo.
    change (p.2 + Z.of_nat (length bs + 1) ≤ 2^64-2) in Hhi.
    change (0 ≤ Z.of_nat (length bs) ≤ 2^64-1). lia.
  Qed.
End Input.
