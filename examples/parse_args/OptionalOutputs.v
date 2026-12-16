From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Indexed TupleView ParseArgs
  ArgumentSlots GraphArguments ArgumentChoice ArgumentExample RequiredObject RequiredSample FirstSlot.
From SnakeEyes.Iris Require Import Contract Ownership Methods CountedGraph GraphArguments
  RequiredSample OptionalSample.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs ArgumentSlots
  HandleTable HandleDrop RootPointer PositionLink PositionCount.
From SnakeEyes.Examples.ParseArgs Require Import Code KeepFirst.

Section Optional.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation word := (ArgumentSlots.encode ptr).
  Local Notation state := (counted γ ρ system typ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation checked := (testable γ tab).

  (* A nonempty tuple, including one containing Python None, supplies
     the first word. The original contents of both cells are arbitrary. *)
  Theorem wp_supplied client pair api pin release f bytes t h rs d e a b x xs :
    matches optional_pair bytes -> read_tuple h t = Some (x :: xs) ->
    (length xs <= 1)%nat ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    promotes γ tab pin -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some (ptr x)⌝ ∗
      cells [d;e] (word x :: patch word [b] (Some <$> xs)) ∗
      checked x ∗ state h (rs ⊎ {[+ x +]}) None }}.
  Proof.
    iIntros (Hm Hrow Hsize) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    have Hloaded : ¬ omitted optional_pair h t by intros [_ He]; congruence.
    have Hr : receipt system typ optional_pair h t = accepted (x :: xs).
    { unfold receipt, unpack. change (contents _ _ h t) with (read_tuple h t).
      rewrite Hrow. destruct xs as [|z [|w rest]]; try done. simpl in Hsize. lia. }
    have Hout : head_result system typ optional_pair h t = Returned x.
    { by rewrite /head_result Hr. }
    iPoseProof (wp_keep_known γ ρ system typ tab client pair api pin release optional_pair
      f bytes t h rs d e a b (optional_valid _ _ Hm) eq_refl Hloaded
      with "Hfn Hpair Hapi [Hpin] Hdrop Ht Hf Hd Hw") as "H"; first by rewrite Hout.
    iApply (wp_wand with "H"). iIntros (v) "($ & _ & H)".
    by iEval (rewrite /returned_words Hout Hr) in "H".
  Qed.

  Theorem wp_default_word client pair api pin release f bytes t h rs d e b x :
    matches optional_pair bytes -> read_tuple h t = Some [] -> live h x ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    promotes γ tab pin -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [word x;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some (ptr x)⌝ ∗ cells [d;e] [word x;b] ∗
      checked x ∗ state h (rs ⊎ {[+ x +]}) None }}.
  Proof.
    iIntros (Hm Hrow Hlive) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    have Hempty : omitted optional_pair h t by split.
    have Hready : prepared word optional_pair h t (word x) x by intros _.
    have Hr := proj1 (omission system typ _ _ _) Hempty.
    have Hout := from_default system typ _ _ _ x Hempty.
    iPoseProof (wp_keep_slot γ ρ system typ tab client pair api pin release optional_pair
      f bytes t h rs d e (word x) b x (optional_valid _ _ Hm) eq_refl Hready
      with "Hfn Hpair Hapi [Hpin] Hdrop Ht Hf Hd Hw") as "H"; first by rewrite Hout.
    iApply (wp_wand with "H"). iIntros (v) "($ & _ & H)".
    by iEval (rewrite /returned_words Hout Hr) in "H".
  Qed.

  (* No second incoming root is needed when the receiver itself is
     the fallback. The returned root replaces the consumed one. *)
  Corollary wp_default_self client pair api pin release f bytes t h rs d e b :
    matches optional_pair bytes -> read_tuple h t = Some [] ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    promotes γ tab pin -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [word t;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some (ptr t)⌝ ∗ cells [d;e] [word t;b] ∗
      checked t ∗ state h (rs ⊎ {[+ t +]}) None }}.
  Proof.
    iIntros (Hm Hrow) "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw".
    iDestruct (valid_argument γ ρ system typ with "Hw Ht") as %[_ Hlive].
    by iApply (wp_default_word client pair api pin release f bytes t h rs d e b t
      Hm Hrow Hlive with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw").
  Qed.

  Corollary wp_default_owned client pair api pin release f bytes t h rs d e b x :
    matches optional_pair bytes -> read_tuple h t = Some [] ->
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    promotes γ tab pin -∗ drops γ tab release -∗
    root γ t -∗ root γ x -∗ name f bytes -∗ cells [d;e] [word x;b] -∗
    state h (rs ⊎ {[+ x +]} ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some (ptr x)⌝ ∗ cells [d;e] [word x;b] ∗
      root γ x ∗ checked x ∗ state h (rs ⊎ {[+ x +]} ⊎ {[+ x +]}) None }}.
  Proof.
    iIntros (Hm Hrow) "Hfn Hpair Hapi Hpin Hdrop Ht Hx Hf Hd Hw".
    iDestruct (valid_argument γ ρ system typ with "Hw Hx") as %[_ Hlive].
    iPoseProof (wp_default_word client pair api pin release f bytes t h _ d e b x
      Hm Hrow Hlive with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & $)". done.
  Qed.
End Optional.

Section Collected.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !refinedcG Σ}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).

  (* The initial image of the second word survives, but its object
     does not. The input tuple stays live through the returned root. *)
  Theorem wp_self_sweep client pair api pin release f bytes d e :
    matches optional_pair bytes ->
    let images := [val_of_loc (ptr target);val_of_loc (ptr value)] in
    fntbl_entry client (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    promotes γ tab pin -∗ drops γ tab release -∗
    name f bytes -∗ cells [d;e] images -∗ fixture_state γ ρ (Original ArgumentExample.Empty) -∗
    WP Call (Val client) [Val (ptr target); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some (ptr target)⌝ ∗ cells [d;e] images ∗
      testable γ tab target ∗ owner_survives γ ρ }}.
  Proof.
    iIntros (Hm images) "Hfn Hpair Hapi Hpin Hdrop Hf Hd (Hw & Ht & Hfacts)".
    iPoseProof (wp_default_self γ ρ system typ tab client pair api pin release f bytes
      target empty_heap reserved d e (val_of_loc (ptr value)) Hm (proj2 empty_omits)
      with "Hfn Hpair Hapi Hpin Hdrop Ht Hf Hd Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "(Hf & Hv & Hd & Hx & Hw)".
    iMod (collect_owner γ ρ with "Hw Hfacts") as "Hgraph".
    iModIntro. by iFrame.
  Qed.
End Collected.
