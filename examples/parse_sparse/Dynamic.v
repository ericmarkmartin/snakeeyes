From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BufferAccess BufferExports
  ParseArgs ParseKeywords ParseGuards ParseScalars ParseViews SparsePinned
  ParseUnits KeywordCode KeywordScan KeywordSteps PinnedRollback.
From SnakeEyes.Iris Require Import KeywordMixed.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion BufferAccess
  ParseArgs ParseKeywords ParseSparse SparsePinned ParseChoice ParseTail KeywordMixed.
Require SnakeEyes.CAPI.ParseGuards SnakeEyes.CAPI.ParseViews SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.VaList.
From SnakeEyes.Examples.ParseSparse Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable ctrl : O -> option O -> control W O E.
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
  Local Notation direct_api := (mixed_direct abi view parser ctrl allow runtime receiver storage).
  Local Notation va_api := (mixed_list abi SparsePinned.tail view parser ctrl allow runtime receiver storage).
  Local Notation mixed := (mixed_api abi view parser ctrl allow runtime receiver storage).
  Local Notation input := (format * loc + ParseScalars.output + ParseGuards.output)%type.
  Local Notation buffer := (ParseViews.slot owned address start auxiliary ticket).

  Lemma wp_sparse_dynamic client api :
    fntbl_entry client (impl_client_sparse api) -∗
    direct_api (kinds false) api -∗ direct_api (kinds false) client.
  Proof.
    refine (wp_mixed_direct abi view parser ctrl allow runtime receiver storage (kinds false)
      ["view";"middle";"flag"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_sparse_type_dynamic client api :
    fntbl_entry client (impl_client_sparse_type api) -∗
    direct_api (kinds true) api -∗ direct_api (kinds true) client.
  Proof.
    refine (wp_mixed_direct abi view parser ctrl allow runtime receiver storage (kinds true)
      ["view";"cls";"middle";"flag"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_sparse_cursor_dynamic project checked client api :
    fntbl_entry client (impl_client_sparse_v api) -∗
    va_api project (kinds checked) api -∗ va_api project (kinds checked) client.
  Proof.
    refine (wp_mixed_list abi SparsePinned.tail view parser ctrl allow runtime receiver storage project
      (kinds checked) "cursor" client api _). check_forwarder.
  Qed.

  Definition returned h k f ns p cls q old n prev g t d fmt i flag out after (v : val) :=
    (handle h t ∗ handle k d ∗ name f fmt ∗ keyword_names ns sparse_names ∗
      ParseGuards.target type_ref g cls ∗ cell q old ∗
      ⌜val_to_Z v i32 = Some (encode_result (λ _,1) 0 out).1⌝ ∗
      buffer TextBuffer (TextBuffer,p) (descriptor i out) ∗
      ParseScalars.scalar_slot Predicate (Predicate,n,prev) flag ∗ runtime after (pending out))%I.

  (* A fresh count is read only once. A test can remove its own last
     dictionary reference while the parser is still holding a temporary.
     Its release then determines the world queried by a duplicate check. *)
  Theorem wp_dynamic {C} (pass : C -> list input -> list loc) cursor
      client h k f ns a p cls q old n prev g t d fmt x z w count i ready flag out after :
    view w t (Some d) [x] count ->
    matches_body (Runtime.ParseSparse.body parser limits (fields g)) fmt ->
    PinnedRollback.prefix vm (ctrl t (Some d)) x z w i ready ->
    PinnedRollback.final vm sm (ctrl t (Some d)) z count i ready flag out after ->
    mixed pass cursor (kinds (present cls)) client -∗ handle h t -∗ handle k d -∗
    name f fmt -∗ keyword_names ns sparse_names -∗
    cursor a (destinations p cls q old n prev) -∗ view_space p -∗
    ParseGuards.target type_ref g cls -∗ cell q old -∗
    ParseScalars.saved i32 n prev -∗ runtime w None -∗
    WP keyword_call ParseArgs.supplied client
      (h,k,f,ns,tt,pass a (destinations p cls q old n prev)) {{ v,
      cursor a (destinations p cls q old n prev) ∗
      returned h k f ns p cls q old n prev g t d fmt i flag out after v }}.
  Proof.
    iIntros (Hv Hfmt Hpre Hlast) "Hclient Hh Hk Hf Hns Hc Hp Hcls Hq Hn Hw".
    have Hok : Iris.KeywordMixed.profile view parser ctrl allow (length (kinds (present cls))) (fields g)
        (destinations p cls q old n prev) w limits fmt sparse_names t (Some d) [x] count.
    { split; last by repeat split; [exact Hv|apply unrestricted].
      split; first done. split; first by simpl; lia. split; [apply names_valid|done]. }
    iPoseProof (wp_mixed abi view parser ctrl allow runtime receiver storage pass cursor
      (kinds (present cls)) client h k f ns a (destinations p cls q old n prev)
      (fields g) w limits fmt sparse_names t (Some d) [x] count Hok eq_refl
      with "Hclient Hh Hk Hf Hns Hc [Hp Hcls Hq Hn] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hk & Hf & Hns & $ & H)".
    iDestruct "H" as (r last [Hresult Hrun]) "[Hslots Hw]".
    apply (pinned_exact vm sm gm (ctrl t (Some d)) g x z w count i ready flag out after
      Hpre Hlast) in Hrun as [-> ->].
    rewrite /returned. iFrame "Hh Hk Hf Hns".
    destruct flag, out; iDestruct "Hslots" as "(Hp & [Hcls Hq] & Hn & _)"; by iFrame.
  Qed.

  Theorem wp_predicate client api h k f ns p q old n prev t d fmt x z w
      count i ready flag out after :
    view w t (Some d) [x] count ->
    matches_body [115;42;124;79;36;112] fmt ->
    PinnedRollback.prefix vm (ctrl t (Some d)) x z w i ready ->
    PinnedRollback.final vm sm (ctrl t (Some d)) z count i ready flag out after ->
    fntbl_entry client (impl_client_sparse api) -∗ direct_api (kinds false) api -∗
    handle h t -∗ handle k d -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    view_space p -∗ cell q old -∗ ParseScalars.saved i32 n prev -∗ runtime w None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[p;q;n]) {{ v,
      returned h k f ns p None q old n prev AnyObject t d fmt i flag out after v }}.
  Proof.
    iIntros (Hv Hfmt Hpre Hlast) "Hfn Hapi Hh Hk Hf Hns Hp Hq Hn Hw".
    iPoseProof (wp_sparse_dynamic with "Hfn Hapi") as "Hclient".
    iPoseProof (wp_dynamic (λ _ : unit, flat_map (spread abi)) (λ _ _, emp%I)
      client h k f ns tt p None q old n prev AnyObject t d fmt x z w count i ready flag out after
      Hv Hfmt Hpre Hlast with "Hclient Hh Hk Hf Hns [] Hp [] Hq Hn Hw") as "H"; try done.
    iApply (wp_wand with "H"). by iIntros (v) "[_ $]".
  Qed.

  Theorem wp_predicate_cursor project client api h k f ns a p cls q old n prev g t d fmt x z w
      count i ready flag out after :
    view w t (Some d) [x] count ->
    matches_body (Runtime.ParseSparse.body parser limits (fields g)) fmt ->
    PinnedRollback.prefix vm (ctrl t (Some d)) x z w i ready ->
    PinnedRollback.final vm sm (ctrl t (Some d)) z count i ready flag out after ->
    fntbl_entry client (impl_client_sparse_v api) -∗
    va_api project (kinds (present cls)) api -∗
    handle h t -∗ handle k d -∗ name f fmt -∗ keyword_names ns sparse_names -∗
    VaList.active project a (flat_map (cursor_args SparsePinned.tail)
      (destinations p cls q old n prev)) -∗
    view_space p -∗ ParseGuards.target type_ref g cls -∗ cell q old -∗
    ParseScalars.saved i32 n prev -∗ runtime w None -∗
    WP keyword_call ParseArgs.supplied client (h,k,f,ns,tt,[a]) {{ v,
      VaList.active project a (flat_map (cursor_args SparsePinned.tail)
        (destinations p cls q old n prev)) ∗
      returned h k f ns p cls q old n prev g t d fmt i flag out after v }}.
  Proof.
    iIntros (Hv Hfmt Hpre Hlast) "Hfn Hapi".
    iPoseProof (wp_sparse_cursor_dynamic with "Hfn Hapi") as "Hclient".
    iApply (wp_dynamic (λ a : loc, λ _, [a])
      (λ a ds, VaList.active project a (flat_map (cursor_args SparsePinned.tail) ds))
      client h k f ns a p cls q old n prev g t d fmt x z w count i ready flag out after
      Hv Hfmt Hpre Hlast with "Hclient").
  Qed.
End Clients.
