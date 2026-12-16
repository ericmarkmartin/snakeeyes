From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs
  ArgumentSlots GraphArguments.
From SnakeEyes.Iris Require Import Contract Ownership Collection Tracing CountedGraph
  CountedSweep GraphArguments.
From SnakeEyes.CAPI Require Import Unary Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop PositionLink PositionReport TemporaryInt.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof.

Section Consume.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation ptr := (address tab).
  Local Notation model := (arguments system typ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation reply := (observed γ ρ system typ tab).

  Definition parsed_pair p h t :=
    publish system typ (unpack model (required p) (arity p) h t).

  Lemma wp_consume release t h rs err :
    drops γ tab release -∗ root γ t -∗ state h (rs ⊎ {[+ t +]}) err -∗
    WP call_ptr release (ptr t) {{ _, state h rs err }}.
  Proof.
    iIntros "#Hdrop Ht Hw".
    iApply ("Hdrop" $! (val_of_loc (ptr t)) (Some t) (λ _, state h rs err)
      with "[]"); first by iPureIntro; apply val_to_of_loc.
    iApply (counted_drop γ ρ id (reserve γ system typ) h rs err t _ with "Ht Hw").
    by iIntros "$".
  Qed.

  (* Save the integer before the release. In particular the caller
     does not load either output, even when the parser succeeds. *)
  Theorem wp_consumed_pair client pair api release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    let r := parsed_pair p h t in
    fntbl_entry client (impl_client_read_and_drop release pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ reply h rs [d;e] [a;b] r v }}.
  Proof.
    iIntros (Hp Hn r) "Hfn Hpair Hapi Hdrop Ht Hf Hd Hw".
    iApply (wp_read_and_drop client pair release (ptr t) f.1 d e _ with "Hfn").
    iApply (forward_pair pair api (ptr t) f tt [d;e] _ eq_refl with "Hpair").
    iPoseProof (wp_observe_format γ ρ system typ tab supplied direct TupleInput 2%nat
      api h (rs ⊎ {[+ t +]}) (Some t) f tt p bytes [d;e] [a;b] Hp Hn eq_refl
      with "Hapi Ht Hf [] Hd Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Ht & Hf & _ & %Hv & Hd & Hw)".
    iSplit; first by iPureIntro; eexists.
    iPoseProof (wp_consume release t h rs (pending (status r)) with "Hdrop Ht Hw") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  (* The deferred graph collector runs after the C call. The cells
     describe the pre-collection words, never fresh loans on survivors. *)
  Theorem wp_swept_pair client pair api release p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    let r := parsed_pair p h t in
    let roots := with_indicator rs (pending (status r)) in
    let after := sweep h roots in
    fntbl_entry client (impl_client_read_and_drop release pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    group_facts γ (records h) -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ reply after rs [d;e] [a;b] r v ∗
      group_facts γ (records after) ∗ retired_facts γ (candidates h roots) }}.
  Proof.
    iIntros (Hp Hn r roots after) "Hfn Hpair Hapi Hdrop Ht Hf Hd Hw Hfacts".
    iPoseProof (wp_consumed_pair client pair api release p f bytes t h rs d e a b
      Hp Hn with "Hfn Hpair Hapi Hdrop Ht Hf Hd Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "(Hf & %Hv & Hd & Hw)".
    iMod (counted_sweep γ ρ (reserve γ system typ h) h rs (pending (status r))
      with "[$Hw $Hfacts]") as "([Hw Hfacts] & Hdead)".
    iModIntro. by iFrame.
  Qed.
End Consume.
