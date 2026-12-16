From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Indexed BufferAccess BufferExports
  ParseArgs ParseKeywords ParseGuards ParseScalars ParseViews SparsePinned.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion BufferAccess
  ParseArgs ParseKeywords ParseSparse SparsePinned.
Require SnakeEyes.CAPI.StackArgs SnakeEyes.CAPI.ScalarStatus.
Require SnakeEyes.CAPI.ReadRelease SnakeEyes.CAPI.ParseProfile.
Require SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.VaList.
From SnakeEyes.Examples.ParseSparse Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable kw : keyword_model W O E.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned type_ref : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable object_address : W -> O -> loc.
  Local Notation handle := (λ h t, live_argument receiver h (Some t)).
  Local Notation parser := (model vm sm gm).
  Local Notation storage := (cells owned type_ref address start auxiliary ticket live object_address).
  Local Notation allow := (λ _ _ _, True).
  Local Notation parse := (direct kw vm sm gm runtime receiver owned type_ref address start auxiliary
    ticket live object_address).
  Local Notation cursor := (via kw vm sm gm runtime receiver owned type_ref address start auxiliary
    ticket live object_address).
  Local Notation ret := (post kw vm sm runtime receiver owned type_ref address start auxiliary ticket).

  Lemma wp_client_sparse client api :
    fntbl_entry client (impl_client_sparse api) -∗ parse false api -∗ parse false client.
  Proof.
    refine (wp_direct abi kw parser allow runtime receiver storage (kinds false)
      ["view";"middle";"flag"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_client_sparse_type client api :
    fntbl_entry client (impl_client_sparse_type api) -∗ parse true api -∗ parse true client.
  Proof.
    refine (wp_direct abi kw parser allow runtime receiver storage (kinds true)
      ["view";"cls";"middle";"flag"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_client_sparse_v project checked client api :
    fntbl_entry client (impl_client_sparse_v api) -∗
    cursor project checked api -∗ cursor project checked client.
  Proof.
    refine (wp_list abi SparsePinned.tail kw parser allow runtime receiver storage project (kinds checked)
      "cursor" client api _). check_forwarder.
  Qed.

  Theorem wp_skip_object client api h k f ns p q old n prev t d x dup z fmt w :
    Indexed.contents (arrays (parser_ops kw)) TuplePayload w t = Some [x] ->
    dictionary kw w d = Some (SparsePinned.supplied dup z) ->
    stable_lookup kw w d -> matches_body [115;42;124;79;36;112] fmt ->
    route vm TextBuffer x w = Request false ->
    fntbl_entry client (impl_client_sparse api) -∗ parse false api -∗
    handle h t -∗ handle k d -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    view_space p -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗ runtime w None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n])
      {{ ret h k f ns p None q old n prev AnyObject t d x dup z fmt w }}.
  Proof.
    iIntros (Ht Hd Hstable Hfmt Hr) "Hclient Hapi Hh Hk Hf Hns Hp Hq Hn Hw".
    iPoseProof (wp_client_sparse with "Hclient Hapi") as "H".
    iApply (wp_sparse kw vm sm gm runtime receiver owned type_ref address start auxiliary ticket
      live object_address client h k f ns p None q old n prev AnyObject t d x dup z fmt w
      Ht Hd Hstable Hfmt Hr with "H Hh Hk Hf Hns Hp [] Hq Hn Hw"). done.
  Qed.

  Theorem wp_skip_type client api h k f ns p c cls q old n prev t d x dup z fmt w :
    Indexed.contents (arrays (parser_ops kw)) TuplePayload w t = Some [x] ->
    dictionary kw w d = Some (SparsePinned.supplied dup z) ->
    stable_lookup kw w d -> matches_body [115;42;124;79;33;36;112] fmt ->
    route vm TextBuffer x w = Request false ->
    fntbl_entry client (impl_client_sparse_type api) -∗ parse true api -∗
    handle h t -∗ handle k d -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    view_space p -∗ type_ref c cls -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗
    runtime w None -∗ WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;c;q;n])
      {{ ret h k f ns p (Some c) q old n prev (OfType cls) t d x dup z fmt w }}.
  Proof.
    iIntros (Ht Hd Hstable Hfmt Hr) "Hclient Hapi Hh Hk Hf Hns Hp Hcls Hq Hn Hw".
    iPoseProof (wp_client_sparse_type with "Hclient Hapi") as "H".
    iApply (wp_sparse kw vm sm gm runtime receiver owned type_ref address start auxiliary ticket
      live object_address client h k f ns p (Some c) q old n prev (OfType cls) t d x dup z fmt w
      Ht Hd Hstable Hfmt Hr with "H Hh Hk Hf Hns Hp Hcls Hq Hn Hw").
  Qed.
End Clients.

Section Consumer.
  Context `{!refinedcG Σ}.

  (* The generated body reads the flag exactly once before release.
     Its caller can lend the original output to a reentering callback. *)
  Lemma wp_client_sparse_consume client api release h k f ns p q n (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_sparse_consume release api) -∗
    WP keyword_call ParseArgs.supplied api (h,k,f,ns,tt,[p;q;n])
      {{ ReadRelease.branch n p release Φ }} -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n]) {{ Φ }}.
  Proof.
    refine (ReadRelease.wp_read_release n p release Φ
      (formals ["view";"middle";"flag"]) 6 4 "saved" _ api client
      (val_of_loc <$> [h;k;f.1;ns.1;p;q;n]) "flag" "view" _ _ _ _ _ _).
    1: ReadRelease.check_reads_first.
    1: apply ParseProfile.pointers_typed.
    all: done.
  Qed.

  Lemma wp_client_sparse_checked client consume probe h k (f ns : input) p q n
      (Φ : val -> iProp Σ) :
    fntbl_entry client (impl_client_sparse_checked probe consume) -∗
    ScalarStatus.steps consume probe n (val_of_loc <$> [h;k;f.1;ns.1;p;q;n]) Φ -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n]) {{ Φ }}.
  Proof.
    refine (ScalarStatus.wp_checked (formals ["view";"middle";"flag"]) "saved" 6 _
      consume probe client (val_of_loc <$> [h;k;f.1;ns.1;p;q;n]) "flag" n Φ _ _ _ _).
    1: StackArgs.check_local.
    1: apply ParseProfile.pointers_typed.
    all: done.
  Qed.
End Consumer.
