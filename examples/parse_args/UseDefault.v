From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs
  ArgumentSlots GraphArguments RequiredObject FirstSlot DefaultOutput.
From SnakeEyes.Iris Require Import Contract Ownership Methods Collection Tracing
  CountedGraph CountedSweep GraphArguments RequiredObject.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop RootPointer PositionLink PositionReport
  PositionCount RequiredObject.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof KeepFirst.

Section Initialized.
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

  (* No premise on the first cell's contents, including when the
     entire argument list can be omitted. The verified client handles
     the store before calling the existing read-and-release worker. *)
  Theorem wp_initialized client keep pair api pin release p f bytes t h rs d e b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    fntbl_entry client (impl_client_keep_or_self keep) -∗
    fntbl_entry keep (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin (chosen system typ p h t t) -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ d ↦|void*| -∗ cell e b -∗
    state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ kept_slot γ ρ system typ tab p h t t rs [d;e] [word t;b] h v }}.
  Proof.
    iIntros (Hp Hn) "Hfn Hkeep Hpair Hapi Hpin Hdrop Ht Hf Hd He Hw".
    iDestruct (valid_argument γ ρ system typ with "Hw Ht") as %[_ Hlive].
    iApply (wp_initialize_steps client keep _ _ _ _ _ with "Hfn Hd").
    iIntros "Hd".
    iApply (wp_keep_slot γ ρ system typ tab keep pair api pin release p f bytes t h rs
      d e (word t) b t Hp Hn (self_prepared _ _ _ _ Hlive)
      with "Hkeep Hpair Hapi Hpin Hdrop Ht Hf [Hd He] Hw").
    by iFrame.
  Qed.

  Theorem wp_optional client keep pair api pin release f bytes t h rs d e b :
    matches two_optional bytes ->
    let out := reply system typ h t in
    fntbl_entry client (impl_client_keep_or_self keep) -∗
    fntbl_entry keep (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    pin_when γ tab pin out -∗ drops γ tab release -∗
    root γ t -∗ name f bytes -∗ d ↦|void*| -∗ cell e b -∗
    state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      cell d (first_bytes system typ word h t) ∗ cell e (second_bytes word h t b) ∗
      success_refs checked out ∗ state h (with_return Some rs out) (pending out) }}.
  Proof.
    iIntros (Hm out) "Hfn Hkeep Hpair Hapi Hpin Hdrop Ht Hf Hd He Hw".
    iPoseProof (wp_initialized client keep pair api pin release two_optional f bytes t h rs d e b
      (valid_optional _ _ Hm) eq_refl with "Hfn Hkeep Hpair Hapi [Hpin] Hdrop Ht Hf Hd He Hw")
      as "H"; first by rewrite reply_chosen.
    iApply (wp_wand with "H"). iIntros (v) "($ & _ & H)".
    rewrite /returned_words reply_chosen patched.
    iDestruct "H" as "($ & ($ & $ & _) & $ & $)".
  Qed.
End Initialized.


From SnakeEyes.Runtime Require Import ArgumentExample.
From SnakeEyes.Iris Require Import DefaultWitness.

Section Rejection.
  Context `{!objectsG Σ nat, !ghost_varG Σ (option nat), !refinedcG Σ}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable tab : table nat.
  Local Notation ptr := (address tab).
  Local Notation word := (ArgumentSlots.encode ptr).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation input := (snapshot Other).

  (* The load and promotion are unreachable, so this client needs no
     service contract for pin. The stored image of the input persists. *)
  Theorem wp_rejection client keep pair api pin release f bytes d e :
    matches two_optional bytes ->
    fntbl_entry client (impl_client_keep_or_self keep) -∗
    fntbl_entry keep (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗ drops γ tab release -∗
    root γ target -∗ name f bytes -∗ d ↦|void*| -∗ cell e (word value) -∗
    counted γ ρ system typ input initial_roots None -∗ group_facts γ (records input) -∗
    WP Call (Val client) [Val (ptr target); Val f.1; Val d; Val e] {{ v,
      name f bytes ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      cell d (word target) ∗ cell e (word value) ∗ rejected_default γ ρ }}.
  Proof.
    iIntros (Hm) "Hfn Hkeep Hpair Hapi Hdrop Ht Hf Hd He Hw Hfacts".
    iPoseProof (wp_optional γ ρ system typ tab client keep pair api pin release f bytes target
      input reserved d e (word value) Hm with "Hfn Hkeep Hpair Hapi [] Hdrop Ht Hf Hd He Hw")
      as "H"; first done.
    iApply wp_fupd. iApply (wp_wand with "H").
    iIntros (v) "(Hf & %Hv & Hd & He & _ & Hw)".
    iMod (collect_rejection γ ρ with "Hw Hfacts") as "Hbad".
    iModIntro. iFrame "Hf Hd He Hbad". done.
  Qed.
End Rejection.
