From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs
  ArgumentSlots GraphArguments RequiredObject FirstSlot NullOutput.
From SnakeEyes.Iris Require Import Contract Ownership Methods Collection Tracing
  CountedGraph CountedSweep GraphArguments RequiredObject.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop RootPointer PositionLink PositionReport
  PositionCount Reference RequiredObject NullOutput.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof KeepFirst.

Section Nullable.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation checked := (testable γ tab).
  Local Notation state := (counted γ ρ system typ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation word := (ArgumentSlots.encode ptr).
  Local Notation ret := (optional_ref (at_pointer tab checked)).

  Lemma wp_missing client pair api pin release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    omitted p h t -> val_to_loc a = Some NULL_loc ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    promotes γ tab pin -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ cells [d;e] [a;b] ∗ state h rs None }}.
  Proof.
    iIntros (Hp Hn Ho Ha) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    iApply (wp_keep_steps client pair pin release (ptr t) f.1 d e _ with "Hfn").
    iApply (forward_pair pair api (ptr t) f tt [d;e] _ eq_refl with "Hpair").
    iPoseProof (wp_observe_format γ ρ system typ tab supplied direct TupleInput 2%nat
      api h (rs ⊎ {[+ t +]}) (Some t) f tt p bytes [d;e] [a;b] Hp Hn eq_refl
      with "Hapi Ht Hf [] Hd Hw") as "H"; first done.
    have Hr : publish system typ (Runtime.ParseArgs.decide (arguments system typ) TupleInput p (Some t) h)
        = accepted [] := proj1 (omission system typ p h t) Ho.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite Hr) in "H".
    iDestruct "H" as "(Ht & Hf & _ & %Hv & [Hd He] & Hw)".
    iApply (null_branch γ tab d pin release (ptr t) v a _ Hv Ha with "Hd Hpin").
    iIntros (w Hw) "Hd".
    iPoseProof (wp_consume γ ρ system typ tab release t h rs None with "Hdrop Ht Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  (* Both a missing output and an exception return NULL. The resource
     for the pending indicator records exactly which case occurred. *)
  Theorem wp_nullable client pair api pin release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    (omitted p h t -> val_to_loc a = Some NULL_loc) ->
    let out := null_result system typ p h t in
    let words := patch word [a;b] (writes (receipt system typ p h t)) in
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    when_success γ tab pin out -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ret (encode_result id None out).1 v ∗
      cells [d;e] words ∗ state h (with_return id rs out) (pending out) }}.
  Proof.
    iIntros (Hp Hn Hready out words) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    unfold words, out.
    destruct (base.decide (omitted p h t)) as [Ho|Hg].
    - rewrite (null_omitted _ _ _ _ _ Ho) (proj1 (omission system typ _ _ _) Ho).
      by iApply (wp_missing client pair api pin release p f bytes t h rs d e a b
        Hp Hn Ho (Hready Ho) with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw").
    - rewrite (null_supplied _ _ _ _ _ Hg) on_object.
      iPoseProof (wp_keep_known γ ρ system typ tab client pair api pin release p f bytes
        t h rs d e a b Hp Hn Hg with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "($ & _ & %Hv & $ & Hx & Hw)".
      destruct (head_result system typ p h t) as [x|err]; iFrame "Hw"; last done.
      iExists (ptr x). iFrame "Hx". iSplit; last done. iPureIntro. split; [done|apply nonnull].
  Qed.
End Nullable.


From SnakeEyes.Runtime Require Import ArgumentExample.
From SnakeEyes.Iris Require Import OptionalSample NullSample.

Section Trace.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !refinedcG Σ}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).

  Theorem wp_empty_sweep client pair api pin release f bytes d e a allow :
    matches (empty_pattern allow) bytes -> val_to_loc a = Some NULL_loc ->
    let old := [a;val_of_loc (ptr value)] in
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    (if allow then promotes γ tab pin else emp) -∗ drops γ tab release -∗
    root γ target -∗ name f bytes -∗ cells [d;e] old -∗
    counted γ ρ system typ empty_heap initial_roots None -∗ group_facts γ (records empty_heap) -∗
    WP Call (Val client) [Val (ptr target); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ cells [d;e] old ∗
      empty_collected γ ρ allow }}.
  Proof.
    iIntros (Hm Ha old) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw Hfacts".
    iPoseProof (wp_nullable γ ρ system typ tab client pair api pin release (empty_pattern allow)
      f bytes target empty_heap reserved d e a (val_of_loc (ptr value)) (empty_valid _ _ Hm)
      (empty_arity allow) (λ _, Ha) with "Hfn Hpair Hapi [Hpin] Hdrop Ht Hf Hd Hw") as "H";
      first by destruct allow.
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "H".
    destruct (empty_encoding allow) as (Hout & Herr & Hroots).
    iEval (rewrite Hout empty_no_writes Herr Hroots) in "H".
    iDestruct "H" as "(Hf & %Hv & Hd & Hw)".
    iMod (collect_empty γ ρ allow with "Hw Hfacts") as "Hgraph".
    iModIntro. iFrame. done.
  Qed.
End Trace.
