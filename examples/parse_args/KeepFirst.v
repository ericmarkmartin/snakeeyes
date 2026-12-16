From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs
  ArgumentSlots GraphArguments RequiredObject FirstSlot.
From SnakeEyes.Iris Require Import Contract Ownership Methods Collection Tracing
  CountedGraph CountedSweep GraphArguments RequiredObject.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop RootPointer PositionLink PositionReport
  PositionCount RequiredObject.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof.

Section Promote.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation checked := (testable γ tab).
  Local Notation state := (counted γ ρ system typ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation report_at := (receipt system typ).
  Local Notation result := (head_result system typ).
  Local Notation word := (ArgumentSlots.encode ptr).

  Local Notation choice := (chosen system typ).

  Definition returned_words p h t rs ps old after out v :=
    (⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
     cells ps (patch word old (writes (report_at p h t))) ∗ success_refs checked out ∗
     state after (with_return Some rs out) (pending out))%I.

  Definition kept p h t rs ps old after v :=
    let out := result p h t in
    (⌜first_object (arguments system typ) p t h out h⌝ ∗
     returned_words p h t rs ps old after out v)%I.

  Definition kept_slot p h t fallback rs ps old after v :=
    let out := choice p h t fallback in
    (⌜choose_slot (arguments system typ) p t fallback h out h⌝ ∗
     returned_words p h t rs ps old after out v)%I.

  (* A successful omission needs a live initialized fallback. No
     condition on the old value is used in any other case. *)
  Theorem wp_keep_slot client pair api pin release p f bytes t h rs d e a b fallback :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat -> prepared word p h t a fallback ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin (choice p h t fallback) -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ kept_slot p h t fallback rs [d;e] [a;b] h v }}.
  Proof.
    iIntros (Hp Hn Hready) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    iApply (wp_keep_steps client pair pin release (ptr t) f.1 d e _ with "Hfn").
    iApply (forward_pair pair api (ptr t) f tt [d;e] _ eq_refl with "Hpair").
    iPoseProof (wp_observe_format γ ρ system typ tab supplied direct TupleInput 2%nat
      api h (rs ⊎ {[+ t +]}) (Some t) f tt p bytes [d;e] [a;b] Hp Hn eq_refl
      with "Hapi Ht Hf [] Hd Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Ht & Hf & _ & %Hv & Hd & Hw)".
    iApply (output_branch tab pin release t d (report_at p h t) v _ Hv).
    iPoseProof (consume_slot γ ρ system typ cell word checked get_slot
      (acquire tab pin) (give_back tab release) p h rs t d [e] a [b] fallback Hready
      with "[] [Hpin] [Hdrop] Ht Hd Hw") as "H".
    - iApply get_slot_ok.
    - by iApply (pin_first with "Hpin").
    - by iApply (give_back_ok with "Hdrop").
    - iApply (run_wand with "H"). iIntros (answer) "(-> & Hd & Hx & Hw)".
      iFrame "Hf Hd Hx Hw". iSplit; iPureIntro.
      + by apply (chosen_exact system typ p h t fallback).
      + by destruct (choice p h t fallback); apply val_to_of_loc.
  Qed.

  Theorem wp_slot_sweep client pair api pin release p f bytes t h rs d e a b fallback :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat -> prepared word p h t a fallback ->
    let out := choice p h t fallback in
    let roots := with_indicator (with_return Some rs out) (pending out) in
    let after := sweep h roots in
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin out -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    group_facts γ (records h) -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ kept_slot p h t fallback rs [d;e] [a;b] after v ∗
      group_facts γ (records after) ∗ retired_facts γ (candidates h roots) }}.
  Proof.
    iIntros (Hp Hn Hready out roots after) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw Hfacts".
    iPoseProof (wp_keep_slot client pair api pin release p f bytes t h rs d e a b fallback Hp Hn
      Hready with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "(Hf & (%Hr & %Hv & Hd & Hx & Hw))".
    iMod (counted_sweep γ ρ (reserve γ system typ h) h _ _
      with "[$Hw $Hfacts]") as "([Hw Hfacts] & Hdead)".
    iModIntro. by iFrame.
  Qed.

  (* A known nonempty tuple needs no fallback, even for |OO.
     The stronger postcondition identifies the actual first item. *)
  Theorem wp_keep_known client pair api pin release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat -> ¬ omitted p h t ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin (result p h t) -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ kept p h t rs [d;e] [a;b] h v }}.
  Proof.
    iIntros (Hp Hn Hready) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    iPoseProof (wp_keep_slot client pair api pin release p f bytes t h rs d e a b t Hp Hn
      (ignore_previous _ _ _ _ _ _ Hready)
      with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & _ & $)".
    iPureIntro. by apply (exact_without_default system typ p h t Hready).
  Qed.

  Theorem wp_keep_first client pair api pin release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat -> (0 < required p)%nat ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin (result p h t) -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ kept p h t rs [d;e] [a;b] h v }}.
  Proof.
    intros Hp Hn Hfirst. apply (wp_keep_known _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hn).
    by intros [Hz _]; lia.
  Qed.

  Theorem wp_keep_sweep client pair api pin release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat -> (0 < required p)%nat ->
    let out := result p h t in
    let roots := with_indicator (with_return Some rs out) (pending out) in
    let after := sweep h roots in
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin out -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    group_facts γ (records h) -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ kept p h t rs [d;e] [a;b] after v ∗
      group_facts γ (records after) ∗ retired_facts γ (candidates h roots) }}.
  Proof.
    iIntros (Hp Hn Hfirst out roots after) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw Hfacts".
    iPoseProof (wp_slot_sweep client pair api pin release p f bytes t h rs d e a b t Hp Hn
      (required_prepared _ _ _ _ _ _ Hfirst)
      with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw Hfacts") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & (_ & $) & $ & $)".
    iPureIntro. by apply (first_exact system typ p h t Hfirst).
  Qed.
End Promote.
