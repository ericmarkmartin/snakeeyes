From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text TupleView ParseArgs
  ArgumentSlots GraphArguments.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphHandles GraphRoots
  CountedGraph GraphArguments.
From SnakeEyes.CAPI Require Import Binding Reference CString AsciiConversion
  ParseArgs ArgumentSlots ArgumentWord HandleTable HandleDrop RootPointer
  PositionLink PositionReport.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof.

Section Outputs.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation ptr := (address tab).
  Local Notation model := (arguments system typ).
  Local Notation ret := (publish system typ).
  Local Notation observed := (PositionReport.observed γ ρ system typ tab).
  Local Notation row := (tuple_outputs γ ρ system typ tab).
  Local Notation hold := (root γ).
  Local Notation read := (formats γ ρ system typ tab).

  Theorem wp_counted_one how client api p f bytes arg h rs dest old :
    valid how p bytes arg -> arity p = 1%nat ->
    fntbl_entry client (one_body how api) -∗ read supplied direct how 1%nat api -∗
    indicator_root γ id arg -∗ name f bytes -∗ cell dest old -∗ state h rs None -∗
    WP parse_call supplied client (location tab arg,f,tt,[dest]) {{ v,
      indicator_root γ id arg ∗ name f bytes ∗
      observed h rs [dest] [old] (ret (Runtime.ParseArgs.decide model how p arg h)) v }}.
  Proof.
    iIntros (Hp Hn) "Hfn Hapi Harg Hf Hd Hw".
    iApply (forward_one how client api (location tab arg) f tt [dest] _ eq_refl
      with "Hfn").
    iPoseProof (wp_observe_format γ ρ system typ tab supplied direct how 1%nat
      api h rs arg f tt p bytes [dest] [old] Hp Hn eq_refl
      with "Hapi Harg Hf [] [Hd] Hw") as "H"; [done|by iFrame|].
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & _ & $)".
  Qed.

  (* Both forms of PyArg_ParseTuple share the exact output rule.
     Recover the number of old words from the physical cells. *)
  Lemma wp_counted_row {A} (via : A -> list loc -> list loc)
      (cursor : A -> list loc -> iProp Σ) n api t f a p bytes h rs ps old :
    valid TupleInput p bytes (Some t) -> arity p = n -> length ps = n ->
    read via cursor TupleInput n api -∗ hold t -∗ name f bytes -∗ cursor a ps -∗
    cells ps old -∗ state h rs None -∗
    WP parse_call via api (ptr t,f,a,ps) {{ v,
      hold t ∗ name f bytes ∗ cursor a ps ∗ row h rs t (required p) n ps old v }}.
  Proof.
    iIntros (Hp Hn Hps) "Hapi Ht Hf Ha Hd Hw".
    iDestruct (big_sepL2_length with "Hd") as %Hlen.
    iPoseProof (wp_observe_format γ ρ system typ tab via cursor TupleInput n
      api h rs (Some t) f a p bytes ps old Hp Hn Hps
      with "Hapi Ht Hf Ha Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    rewrite -Hn. iApply (tuple_observed with "H"). lia.
  Qed.

  Theorem wp_counted_pair client api p f bytes t h rs d e a b :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    fntbl_entry client (impl_client_pair api) -∗ read supplied direct TupleInput 2 api -∗
    hold t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h rs None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      hold t ∗ name f bytes ∗ row h rs t (required p) 2 [d;e] [a;b] v }}.
  Proof.
    iIntros (Hp Hn) "Hfn Hapi Ht Hf Hd Hw".
    iApply (forward_pair client api (ptr t) f tt [d;e] _ eq_refl with "Hfn").
    iPoseProof (wp_counted_row supplied direct 2%nat api t f tt p bytes h rs
      [d;e] [a;b] Hp Hn eq_refl with "Hapi Ht Hf [] Hd Hw") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & _ & $)".
  Qed.

  Theorem wp_counted_cursor project n client api cursor p f bytes t h rs ps old :
    valid TupleInput p bytes (Some t) -> arity p = n -> length ps = n ->
    fntbl_entry client (impl_client_tuple_v api) -∗
    read cursor_pointer (va_cursor project) TupleInput n api -∗
    hold t -∗ name f bytes -∗ va_cursor project cursor ps -∗ cells ps old -∗ state h rs None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val cursor] {{ v,
      hold t ∗ name f bytes ∗ va_cursor project cursor ps ∗ row h rs t (required p) n ps old v }}.
  Proof.
    iIntros (Hp Hn Hps) "Hfn Hapi Ht Hf Ha Hd Hw".
    iApply (forward_cursor client api (ptr t) f cursor ps _ with "Hfn").
    by iApply (wp_counted_row cursor_pointer (va_cursor project) n api t f cursor p bytes
      h rs ps old Hp Hn Hps with "Hapi Ht Hf Ha Hd Hw").
  Qed.

  Theorem wp_counted_unpack client api f bytes t h rs d e a b lo hi min max :
    count lo min -> count hi max -> (min <= max <= 2)%nat ->
    fntbl_entry client (impl_client_unpack api) -∗ unpacker γ ρ system typ tab 2 api -∗
    hold t -∗ optional_cstring_fraction f bytes -∗ cells [d;e] [a;b] -∗ state h rs None -∗
    WP unpack_call client (ptr t,f,lo,hi,[d;e]) {{ v,
      hold t ∗ optional_cstring_fraction f bytes ∗ row h rs t min max [d;e] [a;b] v }}.
  Proof.
    iIntros (Hlo Hhi Hbounds) "Hfn Hapi Ht Hf Hd Hw".
    iApply (forward_unpack client api (ptr t) f lo hi min max [d;e] _ Hlo Hhi eq_refl
      with "Hfn").
    iPoseProof (wp_observe_counts γ ρ system typ tab 2%nat api h rs t f bytes
      lo hi min max [d;e] [a;b] Hlo Hhi Hbounds eq_refl with "Hapi Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iApply (tuple_observed with "H"). by apply (proj2 Hbounds).
  Qed.

  (* With one required and at most one optional object, a singleton
     writes exactly one borrowed word. The two words may even agree
     after the call without the omitted cell acquiring a reference. *)
  Corollary wp_unpack_optional client api f bytes t h rs d e a b lo hi x :
    count lo 1%nat -> count hi 2%nat -> read_tuple h t = Some [x] ->
    fntbl_entry client (impl_client_unpack api) -∗ unpacker γ ρ system typ tab 2 api -∗
    hold t -∗ optional_cstring_fraction f bytes -∗ cells [d;e] [a;b] -∗ state h rs None -∗
    WP unpack_call client (ptr t,f,lo,hi,[d;e]) {{ v,
      ⌜val_to_Z v i32 = Some 1%Z ∧ live h x⌝ ∗ hold t ∗ optional_cstring_fraction f bytes ∗
      cells [d;e] [val_of_loc (ptr x);b] ∗ state h rs None }}.
  Proof.
    iIntros (Hlo Hhi Hxs) "Hfn Hapi Ht Hf Hd Hw".
    iPoseProof (wp_counted_unpack client api f bytes t h rs d e a b lo hi 1%nat 2%nat
      Hlo Hhi ltac:(lia) with "Hfn Hapi Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iEval (rewrite /tuple_outputs Hxs) in "H".
    iDestruct "H" as "(%Hok & $ & $)". iPureIntro.
    destruct Hok as [Hv Hlive]. split; first done. by inversion Hlive.
  Qed.

  Corollary wp_oversized client api p f bytes t h rs d e a b xs :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    read_tuple h t = Some xs -> (2 < length xs)%nat ->
    fntbl_entry client (impl_client_pair api) -∗ read supplied direct TupleInput 2 api -∗
    hold t -∗ name f bytes -∗ cells [d;e] [a;b] -∗ state h rs None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val d; Val e] {{ v,
      ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ hold t ∗ name f bytes ∗
      cells [d;e] [a;b] ∗ state h rs (Some typ) }}.
  Proof.
    iIntros (Hp Hn Hxs Hmany) "Hfn Hapi Ht Hf Hd Hw".
    iPoseProof (wp_counted_pair client api p f bytes t h rs d e a b Hp Hn
      with "Hfn Hapi Ht Hf Hd Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iEval (rewrite /tuple_outputs Hxs (proj2 (Nat.leb_gt _ _) Hmany) andb_false_r) in "H".
    done.
  Qed.
End Outputs.
