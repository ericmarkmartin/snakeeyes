From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text Indexed TupleView ParseArgs
  ArgumentSlots GraphArguments ObjectFormat.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphHandles GraphRoots
  CountedGraph GraphArguments.
From SnakeEyes.CAPI Require Import Binding Reference CString AsciiConversion
  ParseArgs ArgumentSlots ArgumentWord HandleTable HandleDrop RootPointer
  PositionLink.

Section Slots.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation ptr := (address tab).
  Local Notation model := (arguments system typ).
  Local Notation ret := (publish system typ).
  Local Notation input_root := (indicator_root γ id).
  Implicit Types (r : report Id Id) (h : object_heap Id).

  Definition word_result h rs ps old r :=
    (cells ps (patch (encode ptr) old (writes r)) ∗ state h rs (pending (status r)))%I.

  Definition observed h rs ps old r v :=
    (⌜val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (status r)).1⌝ ∗
     word_result h rs ps old r)%I.

  Lemma run_observed h rs req ps old r :
    inspect system typ h req = Some r -> fits system typ h (length ps) r ->
    cells ps old -∗ state h rs None -∗
    run (port γ ρ system typ (encode ptr) put) (req,ps)
      (λ out, ⌜out = r⌝ ∗ word_result h rs ps old r)%I.
  Proof.
    iIntros (Hread Hfits) "Hd Hw".
    iApply (counted_words γ ρ system typ cell (encode ptr) put h rs req ps old r
      Hread Hfits with "[] Hd Hw"). iApply word_store.
  Qed.

  (* Preserving the exact base multiset rules out hidden increments
     for borrowed outputs. This covers a null input in old-style
     calls as well as tuples and direct object arguments. *)
  Theorem wp_observe_format {A}
      (via : A -> list loc -> list loc) (cursor : A -> list loc -> iProp Σ)
      how n api h rs arg f a p bytes ps old :
    valid how p bytes arg -> arity p = n -> length ps = n ->
    let r := ret (decide model how p arg h) in
    formats γ ρ system typ tab via cursor how n api -∗
    input_root arg -∗ name f bytes -∗ cursor a ps -∗ cells ps old -∗ state h rs None -∗
    WP parse_call via api (location tab arg,f,a,ps) {{ v,
      input_root arg ∗ name f bytes ∗ cursor a ps ∗ observed h rs ps old r v }}.
  Proof.
    iIntros (Hvalid Hn Hp r) "#Hapi Harg Hf Ha Hd Hw".
    iDestruct (supplied_arg γ ρ system typ h rs arg with "Hw [Harg]") as %Hlive.
    { rewrite /reference reference_exact. by iFrame. }
    iDestruct "Hw" as "[Hs Hr]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hread : inspect system typ h (Format how arg bytes) = Some r.
    { destruct Hvalid as (Hm & Hkw & _).
      by rewrite /inspect (read_matches p bytes Hm Hkw). }
    have Hfits := decide_fits system typ how p arg h Hclosed Hlive.
    rewrite Hn -Hp in Hfits.
    iPoseProof (run_observed h rs (Format how arg bytes) ps old r Hread Hfits
      with "Hd [Hs Hr]") as "H"; first by iFrame.
    iPoseProof ("Hapi" $! f a ps p bytes arg
      (λ out, ⌜out = r⌝ ∗ name f bytes ∗ cursor a ps ∗ word_result h rs ps old r)%I
        with "[] Hf Ha [H]") as "H"; first done.
    { iApply (run_wand with "H"). by iIntros (out) "[-> $] $ $". }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & Hf & Ha & Hs)". by iFrame.
  Qed.

  Theorem wp_observe_counts n api h rs t f bytes lo hi min max ps old :
    count lo min -> count hi max -> (min <= max <= n)%nat -> length ps = n ->
    let r := ret (unpack model min max h t) in
    unpacker γ ρ system typ tab n api -∗
    root γ t -∗ optional_cstring_fraction f bytes -∗ cells ps old -∗ state h rs None -∗
    WP unpack_call api (ptr t,f,lo,hi,ps) {{ v,
      root γ t ∗ optional_cstring_fraction f bytes ∗ observed h rs ps old r v }}.
  Proof.
    iIntros (Hlo Hhi Hn Hp r) "#Hapi Ht Hf Hd [Hs Hr]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hfits := unpack_fits system typ h n t min max Hclosed (proj2 Hn).
    rewrite -Hp in Hfits.
    iPoseProof (run_observed h rs (Counts (Some t) min max) ps old r eq_refl Hfits
      with "Hd [Hs Hr]") as "H"; first by iFrame.
    iPoseProof ("Hapi" $! f lo hi ps t bytes min max
      (λ out, ⌜out = r⌝ ∗ optional_cstring_fraction f bytes ∗ word_result h rs ps old r)%I
        with "[] Hf [H]") as "H"; first done.
    { iApply (run_wand with "H"). by iIntros (out) "[-> $] $". }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(-> & Hf & Hs)". by iFrame.
  Qed.

  Definition no_outputs h rs ps old err v :=
    (⌜val_to_Z v i32 = Some 0%Z⌝ ∗ cells ps old ∗ state h rs (Some err))%I.

  (* The unwritten suffix remains a list of raw words. Only the
     returned prefix has any relationship with live objects. *)
  Definition tuple_outputs h rs t lo hi ps old v :=
    match read_tuple h t with
    | None => no_outputs h rs ps old system v
    | Some xs =>
        if (lo <=? length xs)%nat && (length xs <=? hi)%nat then
          (⌜val_to_Z v i32 = Some 1%Z ∧ Forall (live h) xs⌝ ∗
           cells ps ((encode ptr <$> xs) ++ drop (length xs) old) ∗
           state h rs None)%I
        else no_outputs h rs ps old typ v
    end.

  Lemma tuple_observed h rs t lo hi ps old v :
    (hi <= length old)%nat ->
    observed h rs ps old (ret (unpack model lo hi h t)) v -∗
    tuple_outputs h rs t lo hi ps old v.
  Proof.
    intros Hlen. unfold tuple_outputs, unpack.
    change (contents _ _ h t) with (read_tuple h t).
    destruct (read_tuple h t) as [xs|] eqn:Hxs; last by iIntros "$".
    destruct (_ && _)%bool eqn:Hok; last by iIntros "$".
    rewrite andb_true_iff !Nat.leb_le in Hok.
    iIntros "(%Hv & Hd & [Hs Hr])".
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hwrites : writes (ret (accepted xs)) = Some <$> xs by done.
    have Hfit : (length xs <= length old)%nat by lia.
    iEval (rewrite Hwrites (patch_prefix _ old xs Hfit)) in "Hd".
    iSplit; last by iFrame. iPureIntro. split; first done.
    by eapply tuple_live.
  Qed.
End Slots.
