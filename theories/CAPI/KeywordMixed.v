From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits KeywordCode KeywordScan.
From SnakeEyes.Iris Require Import Contract ParseUnits KeywordMixed.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseKeywords
  ParseUnits ParseProfile ParseChoice ParseTail ParseSparse.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

(* Preserve the ABI shape check and typed va_list projection of sparse
   parsing while allowing callbacks to mutate the keyword dictionary. *)
Section Projection.
  Context {D K : Type}.
  Variable abi : projection D K.
  Variable signature : tail_types abi.

  Context `{!refinedcG Σ} {W O A Y E : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : unit_model W O A Y E.
  Variable ctrl : O -> option O -> control W O E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Local Notation reference := (live_argument receiver).

  Definition mixed_api {C} (pass : C -> list D -> list loc)
      (cursor : C -> list D -> iProp Σ) kinds api :=
    mixed_spec view m ctrl permit runtime reference slot name keyword_names cursor (length kinds)
      (checked_entry (shape abi kinds) (answer_entry (ParseSparse.call pass api))).

  Definition mixed_direct :=
    mixed_api (λ _ : unit, flat_map (spread abi)) (λ _ _, emp%I).

  Definition mixed_list (project : VaList.projection Σ) :=
    mixed_api (λ p : loc, λ _, [p])
      (λ p ds, VaList.active project p (flat_map (cursor_args signature) ds)).

  Lemma wp_forward_mixed {C} (pass : C -> list D -> list loc) cursor kinds
      (names : list var_name) client api :
    (forall c ds, shape abi kinds ds -> length (pass c ds) = length names) ->
    forwards (formals names) api ->
    fntbl_entry client (forwarder (formals names) api) -∗
    mixed_api pass cursor kinds api -∗ mixed_api pass cursor kinds client.
  Proof.
    iIntros (Hcount Hargs) "#Hfn #Hapi !>".
    iIntros (h k f ns c ds us w p bytes keys t dict xs count Hok)
      "Hhead Hd Hw %Hshape".
    iPoseProof ("Hapi" $! h k f ns c ds us w p bytes keys t dict xs count
      with "[//] Hhead Hd Hw [//]") as "H".
    iApply (wp_forward (formals names) client api
      (val_of_loc <$> (h::k::f.1::ns.1::pass c ds)) with "Hfn H"); first done.
    apply pointers_typed. simpl. by rewrite (Hcount c ds Hshape).
  Qed.

  Lemma wp_mixed_direct kinds names client api :
    arity abi kinds = length names -> forwards (formals names) api ->
    fntbl_entry client (forwarder (formals names) api) -∗
    mixed_direct kinds api -∗ mixed_direct kinds client.
  Proof.
    intros Hwidth. refine (wp_forward_mixed _ _ kinds names client api _).
    intros c ds Hs. by rewrite (argument_count _ _ _ Hs).
  Qed.

  Lemma wp_mixed_list project kinds formal client api :
    forwards (formals [formal]) api ->
    fntbl_entry client (forwarder (formals [formal]) api) -∗
    mixed_list project kinds api -∗ mixed_list project kinds client.
  Proof. refine (wp_forward_mixed _ _ kinds [formal] client api _). done. Qed.

  Lemma wp_mixed {C} (pass : C -> list D -> list loc) cursor kinds
      api h k f ns c ds us w p bytes keys t dict xs count :
    profile view m ctrl permit (length kinds) us ds w p bytes keys t dict xs count ->
    shape abi kinds ds ->
    mixed_api pass cursor kinds api -∗ reference h (Some t) -∗ reference k dict -∗
    name f bytes -∗ keyword_names ns keys -∗ cursor c ds -∗
    fresh slot us ds -∗ runtime w None -∗
    WP keyword_call supplied api (h,k,f,ns,tt,pass c ds) {{ v,
      reference h (Some t) ∗ reference k dict ∗ name f bytes ∗ keyword_names ns keys ∗
      cursor c ds ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (outcome r)).1 ∧
        parse m (ctrl t dict) (compile p keys xs count) us w r after⌝ ∗
      slots slot us ds (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Hok Hshape) "#Hapi Hh Hk Hf Hns Hc Hd Hw".
    iPoseProof ("Hapi" $! h k f ns c ds us w p bytes keys t dict xs count
      with "[//] [Hh Hk Hf Hns Hc] Hd Hw [//]") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "[($ & $ & $ & $ & $) H]".
    iDestruct "H" as (after Hrun) "[Hd Hw]". iExists r,after. by iFrame.
  Qed.
End Projection.
