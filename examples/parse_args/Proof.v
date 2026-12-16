From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Indexed ParseArgs.
From SnakeEyes.Iris Require Import Contract ParseArgs.
From SnakeEyes.CAPI Require Import Binary Ternary Stack StackPair Reference CString
  AsciiConversion Forward ParseArgs.
From SnakeEyes.Runtime Require Import ArgumentChoice.
From SnakeEyes.CAPI Require Import ArgumentChoice.
From SnakeEyes.Examples.ParseArgs Require Import Code.
Local Open Scope string_scope.

Definition one_body how := match how with
  | SingleInput => impl_client_object
  | TupleInput => impl_client_tuple
  end.

Definition selection_body (init : bool) :=
  if init then impl_client_optional_or_self else impl_client_hold.

Section Selection.
  Context `{!refinedcG Σ}.

  Definition initial_cell (init : bool) (h dest : loc) :=
    if init then cell dest (val_of_loc h) else (dest ↦|void*|)%I.

  (* The optional wrapper initializes the destination first. Both
     wrappers branch on the status before reading through it. *)
  Lemma wp_selection init client api promote h f (Φ : val -> iProp Σ) :
    fntbl_entry client (selection_body init promote api) -∗
    (∀ dest, initial_cell init h dest -∗
      WP call_three api h (val_of_loc f) dest {{ parsed promote dest Φ }}) -∗
    WP call_pair client h f {{ Φ }}.
  Proof.
    iIntros "Hfn H".
    iApply (wp_pair_local (void*) "args" "fmt" "item" with "Hfn");
      [by destruct init|by destruct init|by destruct init|].
    iIntros (a b dest Ha Hb) "Ha Hb Hd".
    destruct init; iApply wps_goto;
      [rewrite /pair_local_blocks lookup_fmap; reflexivity| |
       rewrite /pair_local_blocks lookup_fmap; reflexivity| ];
      iNext; rewrite /subst_stmt /subst_l /subst /=.
    - wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      have Hval : has_layout_val (val_of_loc h) void* by apply val_of_loc_n_length.
      iApply (wps_store _ _ _ PtrOp _ _ Hval with "Hd").
      iIntros (Hdest) "Hd". iPoseProof ("H" $! dest with "[Hd]") as "H"; first by iFrame.
      iApply (wps_selection _ a b dest h f api promote _ with "Ha Hb H");
        try done; rewrite /pair_local_blocks lookup_fmap; reflexivity.
    - iPoseProof ("H" $! dest with "Hd") as "H".
      iApply (wps_selection _ a b dest h f api promote _ with "Ha Hb H");
        try done; rewrite /pair_local_blocks lookup_fmap; reflexivity.
  Qed.
End Selection.

Section Parse.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : parser W O E.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation parse := (parse_api live address m runtime receiver).
  Local Notation unpack := (unpack_api live address m runtime receiver).
  Local Notation cursor := (list_api live address m runtime receiver).

  Lemma wp_one how client api :
    fntbl_entry client (one_body how api) -∗ parse how 1 api -∗ parse how 1 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a ps vs p bytes arg w Hok) "Hh Hf Ha Hp Hw".
    iPoseProof ("Hapi" $! h f a ps vs p bytes arg w with "[//] Hh Hf Ha Hp Hw") as "H".
    destruct Hok as [_ [_ Houtputs]]. destruct ps as [|dest [|y rest]]; try done.
    have Hbody : one_body how api = impl_client_object api by destruct how.
    iEval (rewrite Hbody) in "Hfn".
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("out",PtrOp)] client api
      [val_of_loc h;val_of_loc f.1;val_of_loc dest] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_pair_outputs client api :
    fntbl_entry client (impl_client_pair api) -∗
    parse TupleInput 2 api -∗ parse TupleInput 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a ps vs p bytes arg w Hok) "Hh Hf Ha Hp Hw".
    iPoseProof ("Hapi" $! h f a ps vs p bytes arg w with "[//] Hh Hf Ha Hp Hw") as "H".
    destruct Hok as [_ [_ Houtputs]]. destruct ps as [|x [|y [|z rest]]]; try done.
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("first",PtrOp);("second",PtrOp)]
      client api [val_of_loc h;val_of_loc f.1;val_of_loc x;val_of_loc y] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_va project n client api :
    fntbl_entry client (impl_client_tuple_v api) -∗ cursor project n api -∗ cursor project n client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a ps vs p bytes arg w Hok) "Hh Hf Ha Hp Hw".
    iPoseProof ("Hapi" $! h f a ps vs p bytes arg w with "[//] Hh Hf Ha Hp Hw") as "H".
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("cursor",PtrOp)] client api
      [val_of_loc h;val_of_loc f.1;val_of_loc a] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_unpack client api :
    fntbl_entry client (impl_client_unpack api) -∗ unpack 2 api -∗ unpack 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f lo hi ps vs t label min max w Hok) "Hh Hf Hp Hw".
    iPoseProof ("Hapi" $! h f lo hi ps vs t label min max w with "[//] Hh Hf Hp Hw") as "H".
    destruct Hok as (Hlo & Hhi & Hbounds & Houtputs).
    destruct ps as [|x [|y [|z rest]]]; try done. unfold count in Hlo, Hhi.
    iApply (wp_forward [("args",PtrOp);("name",PtrOp);("min_count",IntOp ssize_t);
      ("max_count",IntOp ssize_t);("first",PtrOp);("second",PtrOp)] client api
      [val_of_loc h;val_of_loc f.1;lo;hi;val_of_loc x;val_of_loc y] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Theorem wp_hold client api promote h f bytes t w :
    matches (Pattern 1 0 0) bytes ->
    fntbl_entry client (impl_client_hold promote api) -∗
    parse TupleInput 1 api -∗ xnewref_spec runtime owned live address promote -∗
    live_argument receiver h (Some t) -∗ name f bytes -∗ runtime w None -∗
    WP call_pair client h f.1 {{ held address m runtime receiver owned h f bytes t w }}.
  Proof.
    iIntros (Hmatch) "Hfn Hapi Hpromote Ht Hfmt Hw".
    iApply (wp_selection false with "Hfn"). iIntros (dest) "Hd".
    by iApply (wp_hold_calls live address m runtime receiver owned api promote h f bytes t w dest
      Hmatch with "Hapi Hpromote Ht Hfmt Hd Hw").
  Qed.

  Theorem wp_optional allow client api promote h f bytes t w :
    matches (shape allow) bytes -> h = address w t -> live w t ->
    fntbl_entry client (impl_client_optional_or_self promote api) -∗
    parse TupleInput 1 api -∗ xnewref_spec runtime owned live address promote -∗
    live_argument receiver h (Some t) -∗ name f bytes -∗ runtime w None -∗
    WP call_pair client h f.1 {{ post address m runtime receiver owned allow h f bytes t w }}.
  Proof.
    iIntros (Hmatch Haddr Hlive) "Hfn Hapi Hpromote Ht Hfmt Hw".
    iApply (wp_selection true with "Hfn"). iIntros (dest) "Hd".
    by iApply (wp_calls live address m runtime receiver owned allow h f bytes t w api promote dest
      Hmatch Haddr Hlive with "Hapi Hpromote Ht Hfmt Hd Hw").
  Qed.
End Parse.

From SnakeEyes.CAPI Require Import StackThree WithTemporary.

(* Both calls take two pointers. The result of the second call is saved
   and returned even when null, after dropping the first result. *)
Lemma wp_build_temporary `{!refinedcG Σ} client make hold drop f p g (Φ : val -> iProp Σ) :
  fntbl_entry client (impl_client_build_and_hold drop hold make) -∗
  WP call_pair make f p {{ temporary_steps (λ t, call_pair hold t g) drop Φ }} -∗
  WP call_three client f (val_of_loc p) g {{ Φ }}.
Proof.
  iIntros "Hfn Hstart".
  iApply (wp_three_pair (void*) (void*) "build_format" "item" "parse_format"
    "result" "temporary" with "Hfn"); [done|done|done|].
  iIntros (a b c v t Ha Hb Hc) "Ha Hb Hc Hv Ht".
  iApply wps_goto. { rewrite /three_pair_blocks lookup_fmap. reflexivity. }
  iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
  iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
  iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
  iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
  iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
  iApply (wp_wand with "Hstart"). iIntros (z) "H".
  iApply (wps_choose_pointer (λ h, call_pair hold h g) drop Φ with "Ht H"). iSplit.
  - iIntros "Ht Hnull".
    iApply wps_goto. { rewrite /three_pair_blocks lookup_fmap. reflexivity. }
    iNext. iApply wps_goto. { rewrite /three_pair_blocks lookup_fmap. reflexivity. }
    iNext. iApply wps_return.
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
    iFrame "Ha Hb Hc Hv Ht". iApply "Hnull". iPureIntro. apply val_to_of_loc.
  - iIntros (h Ht) "Ht Hcheck".
    iApply wps_goto. { rewrite /three_pair_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Ht"); first done. iIntros "Ht".
    iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "Hcheck"). iIntros (r) "Hsaved".
    iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Ht with "Ht Hv Hsaved").
    iIntros "Ht Hv Hpost". by iFrame.
Qed.
