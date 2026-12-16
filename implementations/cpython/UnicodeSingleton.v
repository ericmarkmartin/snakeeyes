From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import Increment Retain ReferenceCounts ConstantCounts
  UnicodeFromCode UnicodeEmpty UnicodeSized.
From SnakeEyes.Examples.Codecs Require Import Code.

Local Open Scope Z_scope.

Section Empty.
  Context `{!refinedcG Σ}.

  Theorem wp_client_unicode_empty e rt client api iv (Q : iProp Σ) :
    val_to_Z iv ssize_t = Some 0 ->
    fntbl_entry client (impl_client_sized_unicode api) -∗ fntbl_entry api (sized_body e) -∗
    fntbl_entry (us_empty e) (impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗ low_count (empty_unicode rt) (max_int u32) -∗
    can_retain (empty_unicode rt) Q -∗
    WP call_index client NULL_loc iv {{ v, ⌜v = val_of_loc (empty_unicode rt)⌝ ∗
      low_count (empty_unicode rt) (max_int u32) ∗ Q }}.
  Proof.
    iIntros (Hi) "Hclient Hapi Hget Hrt Hsat Hcount".
    iApply (wp_forward_index _ _ _ _ 0 with "Hclient"); first done.
    iApply (wp_PyUnicode_FromStringAndSize e _ _ _ _ _ Hi with "Hapi").
    rewrite /sized_route. iSplitR; first iApply wp_if_precond_null.
    destruct (decide (NULL_loc ≠ NULL_loc)); first done.
    iPoseProof (wp_unicode_get_empty with "Hget Hrt") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v ->).
    iMod (saturated_retain with "Hsat Hcount") as "[$ $]". done.
  Qed.
End Empty.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (counted_runtime γ ptr outside rest).

  Corollary wp_unicode_empty_root e rt client api iv x w :
    val_to_Z iv ssize_t = Some 0 -> live w x -> ptr x = empty_unicode rt ->
    fntbl_entry client (impl_client_sized_unicode api) -∗ fntbl_entry api (sized_body e) -∗
    fntbl_entry (us_empty e) (impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗ low_count (ptr x) (max_int u32) -∗
    runtime w None -∗ WP call_index client NULL_loc iv {{ v,
      ⌜v = val_of_loc (ptr x)⌝ ∗ low_count (ptr x) (max_int u32) ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hlive Heq) "Hclient Hapi Hget Hrt Hsat Hw".
    iPoseProof (retain_live γ ptr outside rest w x None Hlive with "Hw") as "Hcount".
    rewrite Heq. iApply (wp_client_unicode_empty _ _ _ _ _ _ Hi with "Hclient Hapi Hget Hrt Hsat").
    iApply (can_retain_mono with "Hcount"). by iIntros "[[_ $] $]".
  Qed.
End Counts.
