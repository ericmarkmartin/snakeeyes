From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory StringBuffers.
From SnakeEyes.CPython Require Import Identity UTF8FillCopy.

Lemma cache_extent bytes : length (terminated bytes) = S (length bytes).
Proof. rewrite /terminated length_fmap length_app /=. lia. Qed.

Section Cache.
  Context `{!refinedcG Σ}.

  Lemma nonempty_occupied p (data : val) :
    length data ≠ 0%nat -> p ↦ data -∗ occupied p.
  Proof.
    destruct data as [|b tail]; first done.
    change (b :: tail) with ([b] ++ tail)%list. rewrite heap_mapsto_app.
    iIntros (_) "[Hbyte _]". iExists b. done.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma cache_ticket k bytes :
    cached_block token k bytes ⊣⊢ owned_block token MemDomain k (terminated bytes).
  Proof. by rewrite /cached_block /owned_block cache_extent. Qed.

  (* The type of an allocator ticket alone says nothing about
     pointer equality. Exclusive first bytes rule out aliasing. *)
  Lemma cache_addresses k bytes d (data : val) :
    length data ≠ 0%nat ->
    cached_block token k bytes -∗ d ↦ data -∗ ⌜k.2 ≠ d.2⌝.
  Proof.
    iIntros (Hdata) "[_ Hcache] Hdata".
    iApply (occupied_separate with "[Hcache] [Hdata]").
    - iApply (nonempty_occupied with "Hcache"). by rewrite cache_extent.
    - by iApply (nonempty_occupied with "Hdata").
  Qed.
End Cache.
