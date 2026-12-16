From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile Packing
  BuildValue BuildFormat ObjectBuild.
From SnakeEyes.Iris Require Import ArgumentList Ownership Methods BuildValue ObjectReserve.
From SnakeEyes.CAPI Require Import Reference CString Ternary BuildValue BuildFormat HandleTable
  ObjectBuild.
From SnakeEyes.Examples.BuildValue Require Import Code Proof.

Section Graph.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Variable tab : table Id.
  Local Notation runtime := (ObjectReserve.state policy γ η ρ empty none system).
  Local Notation profile := (model policy empty none system).
  Local Notation hold := (root γ).
  Local Notation owns := (at_pointer tab hold).
  Local Notation ptr := (address tab).
  Local Notation foreign := (builds policy γ η ρ empty none tab).

  Theorem wp_spelled_graph a client api :
    fntbl_entry client (wrapper a api) -∗ foreign (arity a) api -∗
    objects profile runtime owns owns (arity a) client.
  Proof.
    iIntros "Hfn Hlink". iApply (wp_spelled with "Hfn").
    by iApply (direct_api policy γ η ρ empty none system tab with "Hlink").
  Qed.

  Theorem wp_cursor_graph project client api :
    fntbl_entry client (impl_client_vbuild api) -∗
    copies policy γ η ρ empty none tab project api -∗
    via_copy profile runtime owns owns project client.
  Proof.
    iIntros "Hfn Hlink". iApply (wp_vbuild_spelled with "Hfn").
    by iApply (cursor_api policy γ η ρ empty none system tab with "Hlink").
  Qed.

  Definition actual (first second : ownership) x := [(first,(ptr x,x));(second,(ptr x,x))].
  Definition loans first second x :=
    match first,second with Transfer,Transfer => [] | _,_ => [(ptr x,x)] end.

  (* One root suffices to justify both retained reads. A transferred
     occurrence contributes a separate root even at the same address. *)
  Definition borrowed first second x : iProp Σ :=
    match first,second with Transfer,Transfer => emp | _,_ => hold x end.
  Definition transferred first second x : iProp Σ :=
    match first,second with
    | Retain,Retain => emp
    | Transfer,Transfer => hold x ∗ hold x
    | _,_ => hold x
    end.

  Lemma aliases first second x :
    covers (loans first second x) (inputs Retain (actual first second x)).
  Proof.
    destruct first,second; [apply covers_twice|apply covers_self|apply covers_self|apply covers_self].
  Qed.

  Lemma borrow_aliases first second x :
    borrowed first second x ⊣⊢ borrowed_list (live owns) (loans first second x).
  Proof.
    destruct first,second; last done; rewrite /borrowed_list /= right_id; by rewrite live_pointer.
  Qed.

  Lemma move_aliases first second x :
    transferred first second x ⊣⊢
      borrowed_list (live owns) (inputs Transfer (actual first second x)).
  Proof.
    destruct first,second; first done; rewrite /borrowed_list /= right_id;
      by rewrite !live_pointer.
  Qed.

  Theorem wp_alias_pair first second how s client api (p : loc * Qp) x w :
    accepts how [first;second] s ->
    let r := predict policy empty [x;x] w in
    fntbl_entry client (impl_client_two api) -∗ foreign 2%nat api -∗
    cstring_fraction p.1 p.2 s -∗ borrowed first second x -∗ transferred first second x -∗
    runtime w None -∗
    WP call_three client p.1 (ptr x) (ptr x) {{ v,
      ⌜val_to_loc v = Some (outcome_pointer tab r.1)⌝ ∗
      cstring_fraction p.1 p.2 s ∗ borrowed first second x ∗
      success_refs hold r.1 ∗ runtime r.2 (pending r.1) }}.
  Proof.
    iIntros (Hs r) "Hfn Hlink Hf Hl Hm Hw".
    iApply (wp_arguments Pair client api p [ptr x;ptr x] _ eq_refl with "Hfn").
    iEval (rewrite borrow_aliases) in "Hl". iEval (rewrite move_aliases) in "Hm".
    iPoseProof (wp_words policy γ η ρ empty none system tab (direct 2%nat)
      (build_call api) p s [ptr x;ptr x] how (actual first second x) _ w Hs
      (aliases first second x) with "Hlink Hf [] Hl Hm Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (z) "(Hv & Hf & _ & Hl & Hr & Hw)".
    iEval (rewrite -borrow_aliases) in "Hl". destruct how; by iFrame.
  Qed.
End Graph.
