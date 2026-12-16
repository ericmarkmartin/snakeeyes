From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Text TupleView ParseArgs
  GraphArguments ArgumentChoice.
From SnakeEyes.Iris Require Import Ownership Methods GraphArguments.
From SnakeEyes.CAPI Require Import Binary Reference CString AsciiConversion ParseArgs
  HandleTable HandleDrop RootPointer PositionLink.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof Graph.

Definition load_body (allow : bool) :=
  if allow then impl_client_optional_or_self else impl_client_hold.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation runtime := (argument_runtime γ ρ system typ).
  Local Notation model := (arguments system typ).
  Local Notation ptr := (address tab).
  Local Notation addr := (λ _ : object_heap Id, ptr).
  Local Notation hold := (root γ).
  Local Notation receiver := (at_pointer tab hold).
  Local Notation owns := (at_pointer tab (testable γ tab)).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput).

  Lemma receiver_loan t :
    live_argument receiver (ptr t) (Some t) ⊣⊢ hold t.
  Proof. apply live_pointer. Qed.

  (* Both clients decode a single output. The optional client can
     select the tuple itself without a store when the input is empty. *)
  Theorem wp_load allow client api retain t f bytes h :
    matches (shape allow) bytes ->
    let out := answer system typ allow t h in
    fntbl_entry client (load_body allow retain api) -∗ reader 1%nat api -∗
    promotes γ tab retain -∗ hold t -∗ name f bytes -∗ runtime h None -∗
    WP call_pair client (ptr t) f.1 {{ v,
      hold t ∗ name f bytes ∗ ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      success_refs (testable γ tab) out ∗ runtime h (pending out) }}.
  Proof.
    iIntros (Hmatch out) "Hfn Hread Hpromote Hx Hf Hw".
    iPoseProof (parse_api_from_words γ ρ system typ tab supplied direct TupleInput 1%nat
      api with "Hread") as "Hapi".
    iPoseProof (promote_api_from_graph γ ρ system typ tab retain with "Hpromote") as "Hkeep".
    iEval (rewrite -(receiver_loan t)) in "Hx".
    iDestruct (receiver_ready γ ρ system typ tab (ptr t) (Some t) h with "Hx Hw") as %[_ Hlive].
    iAssert (WP call_pair client (ptr t) f.1
        {{ Graph.exact system typ addr runtime receiver owns allow (ptr t) f bytes t h }})%I
      with "[Hfn Hapi Hkeep Hx Hf Hw]" as "H".
    { destruct allow.
      - by iApply (wp_default system typ addr runtime receiver owns true client api retain
          (ptr t) f bytes t h Hmatch eq_refl Hlive with "Hfn Hapi Hkeep Hx Hf Hw").
      - by iApply (wp_required system typ addr runtime receiver owns client api retain
          (ptr t) f bytes t h Hmatch with "Hfn Hapi Hkeep Hx Hf Hw"). }
    iApply (wp_wand with "H"). iIntros (v) "(Hx & $ & _ & Hr)".
    iEval (rewrite receiver_loan) in "Hx". iFrame "Hx". by rewrite returned_pointer.
  Qed.

  Theorem wp_pair_words client api p f bytes t h ps1 ps2 old1 old2 xs :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    (required p <= length xs <= 2)%nat -> read_tuple h t = Some xs ->
    fntbl_entry client (impl_client_pair api) -∗ reader 2%nat api -∗
    hold t -∗ name f bytes -∗ cells [ps1;ps2] [old1;old2] -∗ runtime h None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val ps1; Val ps2]
      {{ prefix addr runtime receiver (ptr t) f bytes t h [ps1;ps2] [old1;old2] xs }}.
  Proof.
    iIntros (Hp Hn Hlen Hxs) "Hfn Hread Hx".
    iApply (wp_pair system typ addr runtime receiver client api p (ptr t) f bytes t h
      ps1 ps2 old1 old2 xs Hp Hn Hlen Hxs with "Hfn [Hread] [Hx]").
    - by iApply (parse_api_from_words with "Hread").
    - by rewrite receiver_loan.
  Qed.

  Theorem wp_pair_copied projection client api cursor p f bytes t h ps1 ps2 old1 old2 xs :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    (required p <= length xs <= 2)%nat -> read_tuple h t = Some xs ->
    fntbl_entry client (impl_client_tuple_v api) -∗
    formats γ ρ system typ tab cursor_pointer (va_cursor projection) TupleInput 2 api -∗
    hold t -∗ name f bytes -∗ va_cursor projection cursor [ps1;ps2] -∗
    cells [ps1;ps2] [old1;old2] -∗ runtime h None -∗
    WP Call (Val client) [Val (ptr t); Val f.1; Val cursor] {{ v,
      va_cursor projection cursor [ps1;ps2] ∗
      prefix addr runtime receiver (ptr t) f bytes t h [ps1;ps2] [old1;old2] xs v }}.
  Proof.
    iIntros (Hp Hn Hlen Hxs) "Hfn Hread Hx".
    iApply (wp_pair_v system typ addr runtime receiver projection client api cursor
      p (ptr t) f bytes t h ps1 ps2 old1 old2 xs Hp Hn Hlen Hxs with "Hfn [Hread] [Hx]").
    - by iApply (parse_api_from_words with "Hread").
    - by rewrite receiver_loan.
  Qed.

  Theorem wp_single how client api :
    fntbl_entry client (one_body how api) -∗
    formats γ ρ system typ tab supplied direct how 1%nat api -∗
    parse_api live addr model runtime receiver how 1 client.
  Proof.
    iIntros "Hfn Hlink". iApply (wp_one with "Hfn").
    by iApply (parse_api_from_words with "Hlink").
  Qed.

  Theorem wp_counts client api :
    fntbl_entry client (impl_client_unpack api) -∗ unpacker γ ρ system typ tab 2%nat api -∗
    unpack_api live addr model runtime receiver 2 client.
  Proof.
    iIntros "Hfn Hlink". iApply (wp_unpack with "Hfn").
    by iApply (unpack_api_from_words with "Hlink").
  Qed.
End Linked.
