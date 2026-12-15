From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits.
From SnakeEyes.Iris Require Import Contract ParseUnits.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseUnits
  ParseProfile ParseChoice ParseTail.
Require SnakeEyes.CAPI.VaList.
Local Open Scope string_scope.

(* Supply the cursor with the format resource. It remains framed
   during conversions because PyArg_VaParse visits a copy. *)
Section Cursor.
  Context `{!refinedcG Σ} {W O A Y E D K : Type}.
  Variable abi : projection D K.
  Variable signature : tail_types abi.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation handle := (λ h t, live_argument receiver h (Some t)).

  Definition bundle args (fc : input * loc) bytes :=
    (name fc.1 bytes ∗ VaList.active project fc.2 args)%I.
  Definition admitted count args w t n us ds bytes :=
    safe_profile m permit count w t n us ds bytes ∧ args = flat_map (cursor_args signature) ds.
  Definition call api (a : loc * (input * loc) * list D) :=
    parse_call cursor_pointer api (a.1.1,a.1.2.1,a.1.2.2,[]).
  Definition cursor_api kinds api :=
    (□ ∀ args, tuple_spec_for m runtime handle slot (bundle args)
      (admitted (length kinds) args) (checked_entry (shape abi kinds) (answer_entry (call api))))%I.

  Lemma wp_forward_cursor kinds formal client api :
    forwards (parser_params [formal]) api ->
    fntbl_entry client (forwarder (parser_params [formal]) api) -∗
    cursor_api kinds api -∗ cursor_api kinds client.
  Proof.
    iIntros (Hforward) "#Hfn #Hapi !>". iIntros (args) "!>".
    iIntros (h [f c] ds t us minimum fmt w Hok) "Hh Hf Hd Hw %Hs".
    iPoseProof ("Hapi" $! args) as "#Hparse".
    iPoseProof ("Hparse" $! h (f,c) ds t us minimum fmt w with "[//] Hh Hf Hd Hw [//]") as "H".
    iApply (wp_forward (parser_params [formal]) client api
      [val_of_loc h;val_of_loc f.1;val_of_loc c] with "Hfn H"); first done.
    check_arguments.
  Qed.

  Lemma wp_cursor kinds api h f c ds t us n bytes w :
    safe_profile m permit (length kinds) w t n us ds bytes -> shape abi kinds ds ->
    cursor_api kinds api -∗ handle h t -∗ name f bytes -∗
    VaList.active project c (flat_map (cursor_args signature) ds) -∗
    fresh slot us ds -∗ runtime w None -∗
    WP parse_call cursor_pointer api (h,f,c,[]) {{ v, handle h t ∗ name f bytes ∗
      VaList.active project c (flat_map (cursor_args signature) ds) ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome r)).1 ∧
        parse m n us t w r after⌝ ∗
      slots slot us ds (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Hok Hs) "#Hapi Hh Hf Hc Hd Hw".
    iPoseProof ("Hapi" $! (flat_map (cursor_args signature) ds)) as "#Hparse".
    iPoseProof ("Hparse" $! h (f,c) ds t us n bytes w with "[] Hh [Hf Hc] Hd Hw [//]") as "H".
    { by iPureIntro. }
    { by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & [$ $] & H)". iDestruct "H" as (after Hparse) "[Hd Hw]".
    iExists r,after. by iFrame.
  Qed.
End Cursor.
