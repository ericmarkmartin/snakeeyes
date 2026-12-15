From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import VectorCall.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import PointerArray VectorArray.

(* A binding made of successive Caesium pointer loads. It never reads
   a prefix slot and never dereferences an empty array. *)
Section Read.
  Context `{!refinedcG Σ}.

  Fixpoint read_addresses (n : nat) (p : loc) (Φ : list loc -> iProp Σ) : iProp Σ :=
    match n with
    | O => Φ []
    | S n => (WP (use{PtrOp} (Val p))%E {{ v,
        ∃ x, ⌜val_to_loc v = Some x⌝ ∗
          read_addresses n (p offset{void*}ₗ 1) (λ tail, Φ (x :: tail)) }})%I
    end.

  Definition read_array (n : nat) : binding Σ loc (list loc).
  Proof.
    refine {| run := read_addresses n |}. induction n as [|n IH].
    - iIntros (p Φ Ψ) "H Hk". by iApply "Hk".
    - iIntros (p Φ Ψ) "H Hk". iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (x Hx) "H". iExists x. iSplit; first done.
      iApply (IH with "H"). iIntros (xs) "H". by iApply "Hk".
  Defined.

  Lemma read_array_exact p q xs :
    pointer_array p q xs -∗
    run (read_array (length xs)) p (λ values, ⌜values = xs⌝ ∗ pointer_array p q xs)%I.
  Proof.
    revert p. induction xs as [|x xs IH]; iIntros (p) "H"; first by iFrame.
    iDestruct "H" as "(%Hal & Hx & Hxs)".
    iApply (wp_deref with "Hx"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hx". rewrite mem_cast_id_loc.
    iExists x. iSplit; first by iPureIntro; apply val_to_of_loc.
    iPoseProof (IH (p offset{void*}ₗ 1) with "Hxs") as "H".
    iApply (run_wand (read_array (length xs)) with "H").
    iIntros (tail) "[-> Hxs]". rewrite pointer_array_cons. by iFrame.
  Qed.

  Lemma read_method_array p q saved xs :
    (q ≤ 1)%Qp -> cells MethodEntry p q saved xs -∗
      pointer_array p q xs ∗ (pointer_array p q xs -∗ cells MethodEntry p q saved xs).
  Proof.
    intros Hq. destruct saved as [old|]; last by iIntros "$ H".
    destruct xs as [|x xs]; first by iIntros "H".
    iIntros "[-> Hcells]".
    iApply (method_keeps_receiver true p x q xs Hq with "[Hcells]"). by iFrame.
  Qed.

  Lemma read_cells kind p q saved xs :
    (q ≤ 1)%Qp -> cells kind p q saved xs -∗
    run (read_array (length xs)) p (λ values, ⌜values = xs⌝ ∗ cells kind p q saved xs)%I.
  Proof.
    iIntros (Hq) "H". destruct kind.
    - destruct saved as [old|]; last by iApply read_array_exact.
      iDestruct "H" as "[Hbefore Hxs]".
      iPoseProof (read_array_exact with "Hxs") as "H".
      iApply (run_wand with "H"). iIntros (values) "[-> Hxs]". by iFrame.
    - iDestruct (read_method_array _ _ _ _ Hq with "H") as "[Hxs Hclose]".
      iPoseProof (read_array_exact with "Hxs") as "H".
      iApply (run_wand with "H"). iIntros (values) "[-> Hxs]". iSplit; first done. by iApply "Hclose".
  Qed.
End Read.
