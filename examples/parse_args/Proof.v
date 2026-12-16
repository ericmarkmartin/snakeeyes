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

Section Frames.
  Context `{!refinedcG Σ}.

  Lemma forward_one how client api h f a ps (Φ : val -> iProp Σ) :
    length ps = 1%nat ->
    fntbl_entry client (one_body how api) -∗
    WP parse_call supplied api (h,f,a,ps) {{ Φ }} -∗
    WP parse_call supplied client (h,f,a,ps) {{ Φ }}.
  Proof.
    iIntros (Houtputs) "Hfn H".
    destruct ps as [|dest [|y rest]]; try done.
    have Hbody : one_body how api = impl_client_object api by destruct how.
    iEval (rewrite Hbody) in "Hfn".
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("out",PtrOp)] client api
      [val_of_loc h;val_of_loc f.1;val_of_loc dest] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma forward_pair client api h f a ps (Φ : val -> iProp Σ) :
    length ps = 2%nat ->
    fntbl_entry client (impl_client_pair api) -∗
    WP parse_call supplied api (h,f,a,ps) {{ Φ }} -∗
    WP parse_call supplied client (h,f,a,ps) {{ Φ }}.
  Proof.
    iIntros (Houtputs) "Hfn H".
    destruct ps as [|x [|y [|z rest]]]; try done.
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("first",PtrOp);("second",PtrOp)]
      client api [val_of_loc h;val_of_loc f.1;val_of_loc x;val_of_loc y] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma forward_cursor client api h f a ps (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_tuple_v api) -∗
    WP parse_call cursor_pointer api (h,f,a,ps) {{ Φ }} -∗
    WP parse_call cursor_pointer client (h,f,a,ps) {{ Φ }}.
  Proof.
    iIntros "Hfn H".
    iApply (wp_forward [("args",PtrOp);("fmt",PtrOp);("cursor",PtrOp)] client api
      [val_of_loc h;val_of_loc f.1;val_of_loc a] with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma forward_unpack client api h f lo hi min max ps (Φ : val -> iProp Σ) :
    count lo min -> count hi max -> length ps = 2%nat ->
    fntbl_entry client (impl_client_unpack api) -∗
    WP unpack_call api (h,f,lo,hi,ps) {{ Φ }} -∗
    WP unpack_call client (h,f,lo,hi,ps) {{ Φ }}.
  Proof.
    iIntros (Hlo Hhi Houtputs) "Hfn H".
    destruct ps as [|x [|y [|z rest]]]; try done. unfold count in Hlo, Hhi.
    iApply (wp_forward [("args",PtrOp);("name",PtrOp);("min_count",IntOp ssize_t);
      ("max_count",IntOp ssize_t);("first",PtrOp);("second",PtrOp)] client api
      [val_of_loc h;val_of_loc f.1;lo;hi;val_of_loc x;val_of_loc y] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.
End Frames.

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
    destruct Hok as [_ [_ Houtputs]].
    by iApply (forward_one how client api h f a ps _ Houtputs with "Hfn H").
  Qed.

  Lemma wp_pair_outputs client api :
    fntbl_entry client (impl_client_pair api) -∗
    parse TupleInput 2 api -∗ parse TupleInput 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a ps vs p bytes arg w Hok) "Hh Hf Ha Hp Hw".
    iPoseProof ("Hapi" $! h f a ps vs p bytes arg w with "[//] Hh Hf Ha Hp Hw") as "H".
    destruct Hok as [_ [_ Houtputs]].
    by iApply (forward_pair client api h f a ps _ Houtputs with "Hfn H").
  Qed.

  Lemma wp_va project n client api :
    fntbl_entry client (impl_client_tuple_v api) -∗ cursor project n api -∗ cursor project n client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f a ps vs p bytes arg w Hok) "Hh Hf Ha Hp Hw".
    iPoseProof ("Hapi" $! h f a ps vs p bytes arg w with "[//] Hh Hf Ha Hp Hw") as "H".
    by iApply (forward_cursor client api h f a ps _ with "Hfn H").
  Qed.

  Lemma wp_unpack client api :
    fntbl_entry client (impl_client_unpack api) -∗ unpack 2 api -∗ unpack 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f lo hi ps vs t label min max w Hok) "Hh Hf Hp Hw".
    iPoseProof ("Hapi" $! h f lo hi ps vs t label min max w with "[//] Hh Hf Hp Hw") as "H".
    destruct Hok as (Hlo & Hhi & Hbounds & Houtputs).
    by iApply (forward_unpack client api h f lo hi min max ps _ Hlo Hhi Houtputs with "Hfn H").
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

Definition temporary_body (twice : bool) :=
  if twice then impl_client_build_pair_and_hold else impl_client_build_and_hold.

Definition build_input (twice : bool) make f p :=
  if twice then call_three make f (val_of_loc p) p else call_pair make f p.

(* The second wrapper reads the same pointer twice for the build call.
   Both save the result of the nested parser, drop the temporary and
   return the saved result even when null. *)
Lemma wp_build_steps `{!refinedcG Σ} twice client make hold drop f p g (Φ : val -> iProp Σ) :
  fntbl_entry client (temporary_body twice drop hold make) -∗
  WP build_input twice make f p {{ temporary_steps (λ t, call_pair hold t g) drop Φ }} -∗
  WP call_three client f (val_of_loc p) g {{ Φ }}.
Proof.
  iIntros "Hfn Hstart".
  iApply (wp_three_pair (void*) (void*) "build_format" "item" "parse_format"
    "result" "temporary" with "Hfn");
    [by destruct twice|by destruct twice|by destruct twice|].
  iIntros (a b c v t Ha Hb Hc) "Ha Hb Hc Hv Ht".
  destruct twice; iApply wps_goto;
    [rewrite /three_pair_blocks lookup_fmap; reflexivity| |
     rewrite /three_pair_blocks lookup_fmap; reflexivity| ];
    iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind;
    iApply wp_call_bind; iApply @wp_value; simpl;
    iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha";
    iApply (wp_ptr_local _ _ _ Hb with "Hb"); iIntros "Hb".
  1: iApply (wp_ptr_local _ _ _ Hb with "Hb"); iIntros "Hb".
  all: iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha";
    iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb";
    iApply (wp_wand with "Hstart"); iIntros (z) "H";
    iApply (wps_choose_pointer (λ h, call_pair hold h g) drop Φ with "Ht H"); iSplit.
  1,3: iIntros "Ht Hnull";
    iApply wps_goto; [rewrite /three_pair_blocks lookup_fmap; reflexivity|];
    iNext; iApply wps_goto; [rewrite /three_pair_blocks lookup_fmap; reflexivity|];
    iNext; iApply wps_return;
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc";
    iFrame "Ha Hb Hc Hv Ht"; iApply "Hnull"; iPureIntro; apply val_to_of_loc.
  all: iIntros (h Ht) "Ht Hcheck";
    iApply wps_goto; [rewrite /three_pair_blocks lookup_fmap; reflexivity|];
    iNext; rewrite /subst_stmt /subst_l /subst /=; wps_bind;
    iApply wp_call_bind; iApply @wp_value; simpl;
    iApply (wp_ptr_local _ _ _ Ht with "Ht"); iIntros "Ht";
    iApply (wp_ptr_local _ _ _ Hc with "Hc"); iIntros "Hc";
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc";
    iApply (wp_wand with "Hcheck"); iIntros (r) "Hsaved";
    iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Ht with "Ht Hv Hsaved");
    iIntros "Ht Hv Hpost"; by iFrame.
Qed.

Lemma wp_build_temporary `{!refinedcG Σ} client make hold drop f p g (Φ : val -> iProp Σ) :
  fntbl_entry client (impl_client_build_and_hold drop hold make) -∗
  WP call_pair make f p {{ temporary_steps (λ t, call_pair hold t g) drop Φ }} -∗
  WP call_three client f (val_of_loc p) g {{ Φ }}.
Proof. apply (wp_build_steps false). Qed.

From SnakeEyes.CAPI Require Import StackArgs TemporaryInt StatusRelease.

Lemma wp_read_and_drop `{!refinedcG Σ} client api release (h f d e : loc) (Φ : val -> iProp Σ) :
  fntbl_entry client (impl_client_read_and_drop release api) -∗
  WP Call (Val api) [Val h; Val f; Val d; Val e] {{ saved_result i32 release Φ h }} -∗
  WP Call (Val client) [Val h; Val f; Val d; Val e] {{ Φ }}.
Proof.
  iIntros "Hfn H".
  iApply (wp_return_after "args" [("fmt",PtrOp);("first",PtrOp);("second",PtrOp)]
    "status" i32 _ api release client h [val_of_loc f;val_of_loc d;val_of_loc e] _
    with "Hfn H"); [check_local|check_arguments].
Qed.

From SnakeEyes.CAPI Require Import OutputCall OutputRelease.

Lemma wp_keep_steps `{!refinedcG Σ} client pair pin release (h f d e : loc) (Φ : val -> iProp Σ) :
  fntbl_entry client (impl_client_keep_first release pin pair) -∗
  WP Call (Val pair) [Val h; Val f; Val d; Val e]
    {{ OutputCall.branch d pin (saved_pointer release Φ h) }} -∗
  WP Call (Val client) [Val h; Val f; Val d; Val e] {{ Φ }}.
Proof.
  iIntros "Hfn H".
  iApply (wp_output_release "args" [("fmt",PtrOp);("first",PtrOp);("second",PtrOp)]
    "result" 2%nat _ pair pin release client h d
    [val_of_loc f; val_of_loc d; val_of_loc e] "first" _ with "Hfn H");
    [check_local|check_arguments|done|done].
Qed.

From SnakeEyes.CAPI Require Import Parameters InitializeOutput.

Lemma wp_initialize_steps `{!refinedcG Σ} client keep (h f d e : loc) (Φ : val -> iProp Σ) :
  fntbl_entry client (impl_client_keep_or_self keep) -∗ d ↦|void*| -∗
  (cell d (val_of_loc h) -∗ WP Call (Val keep) [Val h; Val f; Val d; Val e] {{ Φ }}) -∗
  WP Call (Val client) [Val h; Val f; Val d; Val e] {{ Φ }}.
Proof.
  iIntros "Hfn Hd H".
  iApply (wp_initialize_output
    [("args",PtrOp);("fmt",PtrOp);("first",PtrOp);("second",PtrOp)]
    _ client keep [val_of_loc h;val_of_loc f;val_of_loc d;val_of_loc e]
    0%nat 2%nat "args" "first" h d _ with "Hfn Hd");
    [check_parameters|check_arguments|done|done|done|done|].
  iIntros (Hly) "Hd". iApply "H". iFrame. iPureIntro.
  split; first done. apply val_of_loc_n_length.
Qed.


From SnakeEyes.CAPI Require Import OptionalStatus.

Lemma wp_status_steps `{!refinedcG Σ} client keep release probe (h f d e : loc)
    (Φ : val -> iProp Σ) :
  fntbl_entry client (impl_client_first_status probe release keep) -∗
  WP Call (Val keep) [Val h;Val f;Val d;Val e] {{ status_steps release probe Φ }} -∗
  WP Call (Val client) [Val h;Val f;Val d;Val e] {{ Φ }}.
Proof.
  iIntros "Hfn H".
  iApply (wp_optional_status
    [("args",PtrOp);("fmt",PtrOp);("first",PtrOp);("second",PtrOp)]
    "item" _ keep release probe client [val_of_loc h;val_of_loc f;val_of_loc d;val_of_loc e]
    _ with "Hfn H"); [check_local|check_arguments].
Qed.
