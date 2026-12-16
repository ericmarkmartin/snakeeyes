From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects ParseArgs Lookup
  ArgumentSlots GraphArguments RequiredObject FirstSlot NullOutput.
From SnakeEyes.Iris Require Import Ownership GraphArguments.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs
  ArgumentSlots HandleTable HandleDrop RootPointer PositionLink PositionReport
  NullOutput OptionalStatus GraphStatus.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof NullableOutputs.

Section Status.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation state := (counted γ ρ system typ).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 2%nat).
  Local Notation word := (ArgumentSlots.encode ptr).

  (* On a non-null result the client calls Py_DecRef. On either null
     path it probes the exception type. In all cases only the original
     multiset remains apart from the indicator. *)
  Theorem wp_first_status client keep pair api pin release probe p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    (omitted p h t -> val_to_loc a = Some NULL_loc) ->
    let out := null_result system typ p h t in
    let words := patch word [a;b] (writes (receipt system typ p h t)) in
    fntbl_entry client (impl_client_first_status probe release keep) -∗
    fntbl_entry keep (impl_client_keep_first release pin pair) -∗
    fntbl_entry pair (impl_client_pair api) -∗ reader api -∗
    when_success γ tab pin out -∗ drops γ tab release -∗ probe_when γ ρ tab probe out -∗
    root γ t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h (rs ⊎ {[+ t +]}) None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      ⌜val_to_Z v i32 = Some (optional_status out)⌝ ∗ name f bytes ∗
      cells [d;e] words ∗ state h rs (pending out) }}.
  Proof.
    iIntros (Hp Hn Hready out words) "Hfn Hkeep Hpair Hapi Hpin #Hdrop Hprobe Ht Hf Hd Hw".
    iApply (wp_status_steps client keep release probe _ _ _ _ _ with "Hfn").
    iPoseProof (wp_nullable γ ρ system typ tab keep pair api pin release p f bytes t h rs
      d e a b Hp Hn Hready with "Hkeep Hpair Hapi Hpin Hdrop Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hf & Hv & Hd & Hw)".
    iApply (classify γ ρ tab id (reserve γ system typ) release probe h rs out v _
      with "Hdrop Hprobe Hv Hw").
    iIntros "Hw". iFrame "Hw Hd Hf". iPureIntro. by destruct out as [[x|]|err].
  Qed.
End Status.
