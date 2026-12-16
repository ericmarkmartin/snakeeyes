From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text ParseArgs ParseKeywords ArgumentSlots
  KeywordCode KeywordFlow KeywordRun KeywordEdit KeywordHeap KeywordPin.
From SnakeEyes.Iris Require Import Contract KeywordAPI KeywordFlow KeywordClients.
From SnakeEyes.CAPI Require Import Reference AsciiConversion ParseArgs ParseKeywords
  OutputCall KeywordFlow KeywordPin.
From SnakeEyes.Examples.ParseKeywords Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable address : nat -> loc.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation scanner := (λ (_ : nat) (_ : option nat), as_operations pinned).
  Local Notation parse := (dynamic_api view scanner runtime (λ _,address) receiver).
  Local Notation live_at := (λ w, live (graph w)).
  Local Notation encode := (λ x,val_of_loc (address x)).

  Lemma usable_second fails r last :
    (address early).2 <> 0 ->
    K.run (as_operations pinned) task (before fails) r last ->
    usable (λ _, address) live_at 1%nat r last.
  Proof.
    intros Hnz Hrun _. destruct (KeywordPin.written fails _ _ Hrun) as [saved Hwrite].
    exists saved,early. split; first done. split; first apply retained. done.
  Qed.

  Lemma invalid_unprotected r last :
    K.run (as_operations model) (KeywordEdit.task Remove) (initial Remove) r last ->
    ~usable (λ _,address) (λ w,live (KeywordHeap.heap w)) 1%nat r last.
  Proof.
    intros Hrun Huse. destruct (outcome Remove r last Hrun) as [Hout ->].
    have Hstatus : status r = Returned tt by exact (f_equal status Hout).
    destruct (Huse Hstatus) as (w & x & Hwrite & Hlive & _).
    destruct (published_early Remove _ _ Hrun) as (s & Hsame & _).
    rewrite Hsame in Hwrite. injection Hwrite as _ <-.
    by apply (gone_dead (finished Remove) eq_refl).
  Qed.

  Theorem wp_pinned fails client api promote h k f ns p q r a b c bytes :
    matches pattern bytes -> (address early).2 <> 0 ->
    fntbl_entry client (impl_client_keyword_ref promote api) -∗
    parse 3 api -∗ xnewref_spec runtime owned live_at (λ _,address) promote -∗
    live_argument receiver h (Some tuple) -∗ live_argument receiver k (Some dictionary) -∗
    name f bytes -∗ keyword_names ns sparse_names -∗ cells [p;q;r] [a;b;c] -∗
    runtime (before fails) None -∗
    WP keyword_call supplied client (h,k,f,ns,tt,[p;q;r]) {{ value,
      live_argument receiver h (Some tuple) ∗ live_argument receiver k (Some dictionary) ∗
      name f bytes ∗ keyword_names ns sparse_names ∗
      cells [p;q;r] (patch encode [a;b;c] (writes (response (mode fails)))) ∗
      ⌜val_to_loc value = Some (if fails then NULL_loc else address early)⌝ ∗
      new_ref_result runtime owned (result fails) (after fails) value }}.
  Proof.
    iIntros (Hbytes Hnz) "Hfn Hapi Hpromote Ht Hd Hf Hnames Hp Hw".
    have Hview : valid view 3 (before fails) pattern bytes sparse_names tuple (Some dictionary)
      [first] 2.
    { split; first done. split; first apply pattern_names.
      split; first by unfold arity,positional,pattern; simpl; lia.
      split; first done. split; first done. split; first done.
      split; first apply tuple_source. by destruct fails. }
    iApply (wp_keyword_ref with "Hfn").
    iPoseProof (wp_select view scanner runtime (λ _,address) live_at receiver owned api promote
      h k f ns [p;q;r] [a;b;c] pattern bytes sparse_names tuple (Some dictionary)
      (before fails) [first] 2 1%nat q Hview eq_refl
      (λ out last, usable_second fails out last Hnz)
      with "Hapi Hpromote Ht Hd Hf Hnames Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (branch_mono with "H"). iIntros (value) "($ & $ & $ & $ & H)".
    iDestruct "H" as (out last Hrun) "[Hp Hout]".
    destruct (KeywordPin.parsed fails _ _ Hrun) as [Hreply ->].
    rewrite -Hreply -(patch_erased encode _ out). iFrame "Hp".
    have Hstatus : status out = status (response (mode fails)) by exact (f_equal status Hreply).
    iEval (rewrite /selected Hstatus) in "Hout".
    destruct fails.
    - iDestruct "Hout" as "[%Hv Hw]". by iFrame.
    - iDestruct "Hout" as (saved x [Hwrite Hv]) "[Href Hw]".
      destruct (KeywordPin.written false _ _ Hrun) as [s Hsame]. rewrite Hsame in Hwrite.
      injection Hwrite as _ <-. by iFrame.
  Qed.
End Clients.
