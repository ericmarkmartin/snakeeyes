From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListRegion.

Local Open Scope Z_scope.

Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The token being supplied describes a particular family of
     allocations. No constraint is imposed on the host allocator. *)
  Definition fixed_blocks bytes :=
    ∀ base n, token MemDomain base n -∗ ⌜Z.of_nat n = bytes⌝.

  Lemma signed_fixed bytes :
    fixed_blocks bytes -> bytes ≤ max_int i64 -> signed_blocks token.
  Proof.
    intros Hfixed Hlimit base n. iIntros "H".
    iDestruct (Hfixed with "H") as %->. done.
  Qed.

  Lemma list_capacity_fixed base xs cap bytes :
    fixed_blocks bytes -> xs ≠ [] ->
    list_slots token base xs cap -∗ ⌜(cap * 8)%Z = bytes⌝.
  Proof.
    iIntros (Hfixed Hnonempty) "Hslots".
    iDestruct "Hslots" as (data [_ Hdata]) "Hblock".
    destruct data as [vals|]; last by destruct Hdata as [-> _].
    destruct Hdata as [Hlen _]. iDestruct "Hblock" as "([_ Hticket] & _)".
    iDestruct (Hfixed with "Hticket") as %Hbytes. by rewrite -Hbytes Hlen.
  Qed.

  Lemma four_slots base xs cap :
    fixed_blocks 32 -> xs ≠ [] -> list_slots token base xs cap -∗ ⌜cap = 4⌝.
  Proof.
    iIntros (Hfixed Hnonempty) "Hslots".
    iDestruct (list_capacity_fixed _ _ _ _ Hfixed Hnonempty with "Hslots") as %H.
    iPureIntro. lia.
  Qed.

  (* One way to obtain such a token is to retain the exact size of a
     known block. The underlying allocation capability stays linear. *)
  Definition fixed_ticket (bytes : Z) domain base n : iProp Σ :=
    (token domain base n ∗ ⌜domain = MemDomain -> Z.of_nat n = bytes⌝)%I.
End Allocation.

Section Restrict.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable bytes : Z.

  Lemma fixed_ticket_size : fixed_blocks (fixed_ticket token bytes) bytes.
  Proof. intros base n. iIntros "[_ %H]". iPureIntro. by apply H. Qed.

  Lemma fixed_list_slots base xs cap :
    cap * 8 = bytes ->
    list_slots (fixed_ticket token bytes) base xs cap ⊣⊢ list_slots token base xs cap.
  Proof.
    intros Hcap. iSplit; iIntros "H"; iDestruct "H" as (data Hdata) "Hblock";
      iExists data; iSplit; [done| |done|].
    - destruct data as [vals|]; last done.
      iDestruct "Hblock" as "((Halign & Hticket & _) & Hdata)". by iFrame.
    - destruct data as [vals|]; last done.
      iDestruct "Hblock" as "((Halign & Hticket) & Hdata)".
      iFrame. iPureIntro. intros _. by rewrite (proj1 (proj2 Hdata)) Hcap.
  Qed.
End Restrict.
