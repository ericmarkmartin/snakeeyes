From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords
  ParseUnits ParseSchedule ParseSparse.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSparse.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseKeywords
  ParseUnits ParseProfile ParseChoice.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition formals tail := pointer_params ("args"::"kwargs"::"fmt"::"names"::tail).

(* The same signature directs both the flat variadic call and the
   interpretation of a cursor. Count every pointer before zipping. *)
Record tail_types {D K} (abi : projection D K) := TailTypes {
  types : K -> list VaList.pointer_kind;
  size : forall k, length (types k) = width abi k
}.
Arguments TailTypes {D K abi} _ _.
Arguments types {D K abi} _.
Arguments size {D K abi} _.

Section Projection.
  Context {D K : Type}.
  Variable abi : projection D K.
  Variable signature : tail_types abi.

  Definition cursor_args d :=
    zip_with VaList.Ptr (types signature (classify abi d)) (spread abi d).

  Lemma cursor_length d : length (cursor_args d) = length (spread abi d).
  Proof. by rewrite /cursor_args length_zip_with size checked Nat.min_id. Qed.

  Context `{!refinedcG Σ} {W O A Y E : Type}.
  Variable kw : keyword_model W O E.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Local Notation reference := (live_argument receiver).

  Definition call {C} (pass : C -> list D -> list loc) api (a : ParseSparse.arguments loc input input C D) : expr :=
    let '(h,k,f,ns,c,ds) := a in
      keyword_call supplied api (h,k,f,ns,tt,pass c ds).

  Definition keyword_api {C} (pass : C -> list D -> list loc)
      (cursor : C -> list D -> iProp Σ) kinds api :=
    ParseSparse.keyword_spec kw m permit runtime reference slot name keyword_names cursor (length kinds)
      (checked_entry (shape abi kinds) (answer_entry (call pass api))).

  Definition direct_api :=
    keyword_api (λ _ : unit, flat_map (spread abi)) (λ _ _, emp%I).

  Definition list_api (project : VaList.projection Σ) :=
    keyword_api (λ p : loc, λ _, [p])
      (λ p ds, VaList.active project p (flat_map cursor_args ds)).

  Lemma wp_forward_keywords {C} (pass : C -> list D -> list loc) cursor kinds
      (names : list var_name) client api :
    (forall c ds, shape abi kinds ds -> length (pass c ds) = length names) ->
    forwards (formals names) api ->
    fntbl_entry client (forwarder (formals names) api) -∗
    keyword_api pass cursor kinds api -∗ keyword_api pass cursor kinds client.
  Proof.
    iIntros (Hcount Hargs) "#Hfn #Hapi !>". iIntros (h k f ns c ds p us bytes keys arg dict w Hok)
      "Hh Hk Hf Hns Hc Hd Hw %Hshape".
    iPoseProof ("Hapi" $! h k f ns c ds p us bytes keys arg dict w
      with "[//] Hh Hk Hf Hns Hc Hd Hw [//]") as "H".
    iApply (wp_forward (formals names) client api
      (val_of_loc <$> (h::k::f.1::ns.1::pass c ds)) with "Hfn H"); first done.
    apply pointers_typed. simpl. by rewrite (Hcount c ds Hshape).
  Qed.

  Lemma wp_direct kinds names client api :
    arity abi kinds = length names -> forwards (formals names) api ->
    fntbl_entry client (forwarder (formals names) api) -∗
    direct_api kinds api -∗ direct_api kinds client.
  Proof.
    intros Hwidth. refine (wp_forward_keywords _ _ kinds names client api _).
    intros c ds Hs. by rewrite (argument_count _ _ _ Hs).
  Qed.

  Lemma wp_list project kinds formal client api :
    forwards (formals [formal]) api ->
    fntbl_entry client (forwarder (formals [formal]) api) -∗
    list_api project kinds api -∗ list_api project kinds client.
  Proof. refine (wp_forward_keywords _ _ kinds [formal] client api _). done. Qed.

  Lemma wp_parse kinds api h k f ns ds p us bytes keys arg dict w :
    ParseSparse.profile kw m permit (length kinds) p us ds bytes keys arg dict w -> shape abi kinds ds ->
    direct_api kinds api -∗ reference h arg -∗ reference k dict -∗ name f bytes -∗
    keyword_names ns keys -∗ fresh slot us ds -∗ runtime w None -∗
    WP keyword_call supplied api (h,k,f,ns,tt,flat_map (spread abi) ds) {{ v,
      reference h arg ∗ reference k dict ∗ name f bytes ∗ keyword_names ns keys ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (outcome r)).1 ∧
        parse kw m p us keys arg dict w r after⌝ ∗
      slots slot us ds (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Hok Hshape) "#Hapi Hh Hk Hf Hns Hd Hw".
    iPoseProof ("Hapi" $! h k f ns tt ds p us bytes keys arg dict w
      with "[//] Hh Hk Hf Hns [] Hd Hw [//]") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & $ & $ & _ & H)".
    iDestruct "H" as (after Hrun) "[Hd Hw]". iExists r,after. by iFrame.
  Qed.
End Projection.
