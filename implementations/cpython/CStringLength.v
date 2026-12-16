From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary CString StringBuffers.
From SnakeEyes.CPython Require Import ASCIIMask BytePrefix UnicodeApi.

Local Open Scope Z_scope.

Section Prefix.
  Context `{!refinedcG Σ}.

  (* A libc service on a NUL-free sequence followed by its sentinel.
     The precondition exposes only the prefix that strlen reads. *)
  Definition strlen_bytes api :=
    (□ ∀ p q bs, ⌜p.2 ≠ 0 ∧ byte0 ∉ bs⌝ -∗ p ↦{q} terminated bs -∗
      WP call_ptr api p {{ r, ⌜val_to_Z r u64 = Some (Z.of_nat (length bs))⌝ ∗
        p ↦{q} terminated bs }})%I.

  Lemma strlen_full api : strlen_bytes api -∗ strlen_spec api.
  Proof.
    iIntros "#Hstrlen !>" (p data) "(%bs & %Hp & Hdata)".
    destruct Hp as [Hnz [<- Hclean]].
    iPoseProof ("Hstrlen" $! p 1%Qp bs with "[] Hdata") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "[%Hr Hdata]".
    rewrite bytes_octets_count. iSplit; first done. iExists bs. by iFrame.
  Qed.

  Theorem wp_strlen_bytes api p q bs :
    p.2 ≠ 0 -> strlen_bytes api -∗ p ↦{q} terminated bs -∗
    WP call_ptr api p {{ r,
      ⌜val_to_Z r u64 = Some (Z.of_nat (length (byte_prefix bs)))⌝ ∗ p ↦{q} terminated bs }}.
  Proof.
    iIntros (Hnz) "#Hstrlen Hdata".
    destruct (byte_prefix_terminated bs) as [suffix Hsuffix].
    iEval (rewrite /terminated Hsuffix fmap_app heap_mapsto_app) in "Hdata".
    iDestruct "Hdata" as "[Hprefix Hrest]".
    iPoseProof ("Hstrlen" $! p q (byte_prefix bs) with "[] Hprefix") as "Hcall".
    { iPureIntro. split; last apply byte_prefix_clean. done. }
    iApply (wp_wand with "Hcall"). iIntros (r) "[$ Hprefix]".
    iEval (rewrite /terminated Hsuffix fmap_app heap_mapsto_app). by iSplitL "Hprefix".
  Qed.
End Prefix.
