From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ParseKeywords ArgumentSlots
  KeywordCode KeywordFlow KeywordRun KeywordEdit KeywordHeap.
From SnakeEyes.Iris Require Import Contract KeywordAPI KeywordFlow KeywordClients.
From SnakeEyes.CAPI Require Import Reference AsciiConversion Forward ParseArgs ParseKeywords KeywordFlow.
From SnakeEyes.Examples.ParseKeywords Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : O -> option O -> operations W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable address : W -> O -> loc.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation parse := (dynamic_api view m runtime address receiver).
  Local Notation cursor := (dynamic_list_api view m runtime address receiver).

  Lemma wp_dynamic_pair client api :
    fntbl_entry client (impl_client_pair api) -∗ parse 2 api -∗ parse 2 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k f ns a ps vs p bytes names arg kw w xs count Hok)
      "Hargs Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs p bytes names arg kw w xs count with
      "[//] Hargs Hp Hw") as "H".
    destruct Hok as [_ Houtputs]. destruct ps as [|x [|y [|z rest]]]; try done.
    iApply (wp_forward [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
      ("first",PtrOp);("second",PtrOp)] client api
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;val_of_loc x;val_of_loc y]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_dynamic_triple client api :
    fntbl_entry client (impl_client_triple api) -∗ parse 3 api -∗ parse 3 client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k f ns a ps vs p bytes names arg kw w xs count Hok)
      "Hargs Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs p bytes names arg kw w xs count with
      "[//] Hargs Hp Hw") as "H".
    destruct Hok as [_ Houtputs]. destruct ps as [|x [|y [|z [|u rest]]]]; try done.
    iApply (wp_forward [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
      ("first",PtrOp);("second",PtrOp);("third",PtrOp)] client api
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;val_of_loc x;val_of_loc y;val_of_loc z]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_dynamic_list project n client api :
    fntbl_entry client (impl_client_keywords_v api) -∗
    cursor project n api -∗ cursor project n client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h k f ns a ps vs p bytes names arg kw w xs count Hok)
      "Hargs Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps vs p bytes names arg kw w xs count with
      "[//] Hargs Hp Hw") as "H".
    iApply (wp_forward [("args",PtrOp);("kwargs",PtrOp);("fmt",PtrOp);("names",PtrOp);
      ("cursor",PtrOp)] client api
      [val_of_loc h;val_of_loc k;val_of_loc f.1;val_of_loc ns.1;val_of_loc a]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.
End Clients.

Section Examples.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable address : nat -> loc.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation machine := (λ (_ : nat) (_ : option nat), as_operations model).
  Local Notation parse :=
    (dynamic_api view machine runtime (λ _,address) receiver).
  Local Notation cursor :=
    (dynamic_list_api view machine runtime (λ _,address) receiver).
  Local Notation encode := (λ x,val_of_loc (address x)).

  Definition expected mode ps old v :=
    (⌜code_result v (status (response mode))⌝ ∗
      runtime (finished mode) (pending_error (status (response mode))) ∗
      cells ps (patch encode old (writes (response mode))))%I.

  Lemma wp_scenario {A} args (cursor : A -> list loc -> iProp Σ)
      mode client h k f ns a ps old bytes :
    matches (shape mode) bytes -> length ps = length (labels mode) ->
    api_spec view machine runtime (λ _,address) receiver args cursor (length ps) client -∗
    live_argument receiver h (Some tuple) -∗ live_argument receiver k (Some dictionary) -∗
    name f bytes -∗ keyword_names ns (labels mode) -∗ cursor a ps -∗ cells ps old -∗
    runtime (initial mode) None -∗
    WP keyword_call args client (h,k,f,ns,a,ps) {{ v,
      live_argument receiver h (Some tuple) ∗ live_argument receiver k (Some dictionary) ∗
      name f bytes ∗ keyword_names ns (labels mode) ∗ cursor a ps ∗ expected mode ps old v }}.
  Proof.
    iIntros (Hbytes Hlen) "#Hapi Ht Hd Hf Hns Ha Hp Hw".
    iEval (rewrite Hlen) in "Hapi".
    iPoseProof (wp_dynamic view machine runtime (λ _,address) receiver args cursor _ client
      h k f ns a ps old _ _ _ _ _ _ _ _ (valid_initial mode bytes Hbytes) Hlen
      with "Hapi Ht Hd Hf Hns Ha Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & $ & H)".
    iDestruct "H" as (r after [Hstep Hv]) "[Hw Hp]".
    destruct (outcome mode r after Hstep) as [Hr ->].
    rewrite /expected -Hr -(patch_erased encode _ r). by iFrame.
  Qed.

  (* A later callback can delete the first named value, insert
     another keyword, return a miss, or raise after two stores. *)
  Theorem wp_changing_keywords mode client api h k f ns p q r a b c bytes :
    mode <> Alias -> matches (shape mode) bytes ->
    fntbl_entry client (impl_client_triple api) -∗ parse 3 api -∗
    live_argument receiver h (Some tuple) -∗ live_argument receiver k (Some dictionary) -∗
    name f bytes -∗ keyword_names ns (labels mode) -∗ cells [p;q;r] [a;b;c] -∗
    runtime (initial mode) None -∗
    WP keyword_call supplied client (h,k,f,ns,tt,[p;q;r]) {{ v,
      live_argument receiver h (Some tuple) ∗ live_argument receiver k (Some dictionary) ∗
      name f bytes ∗ keyword_names ns (labels mode) ∗
      expected mode [p;q;r] [a;b;c] v }}.
  Proof.
    iIntros (Hthree Hbytes) "#Hfn #Hapi Ht Hd Hf Hns Hp Hw".
    iPoseProof (wp_dynamic_triple with "Hfn Hapi") as "#Hclient".
    iApply (wp_wand with "[Ht Hd Hf Hns Hp Hw]").
    - iApply (wp_scenario supplied direct mode client h k f ns tt [p;q;r] [a;b;c] bytes
        Hbytes with "Hclient Ht Hd Hf Hns [] Hp Hw"); [by destruct mode|done].
    - by iIntros (v) "($ & $ & $ & $ & _ & $)".
  Qed.

  Theorem wp_matching_alias client api h k f ns p q a b bytes :
    matches (shape Alias) bytes ->
    fntbl_entry client (impl_client_pair api) -∗ parse 2 api -∗
    live_argument receiver h (Some tuple) -∗ live_argument receiver k (Some dictionary) -∗
    name f bytes -∗ keyword_names ns (labels Alias) -∗ cells [p;q] [a;b] -∗
    runtime (initial Alias) None -∗
    WP keyword_call supplied client (h,k,f,ns,tt,[p;q]) {{ v,
      live_argument receiver h (Some tuple) ∗ live_argument receiver k (Some dictionary) ∗
      name f bytes ∗ keyword_names ns (labels Alias) ∗
      expected Alias [p;q] [a;b] v }}.
  Proof.
    iIntros (Hbytes) "#Hfn #Hapi Ht Hd Hf Hns Hp Hw".
    iPoseProof (wp_dynamic_pair with "Hfn Hapi") as "#Hclient".
    iPoseProof (wp_scenario supplied direct Alias client h k f ns tt [p;q] [a;b] bytes
      Hbytes eq_refl with "Hclient Ht Hd Hf Hns [] Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & $ & $ & _ & $)".
  Qed.

  Theorem wp_matching_alias_v project client api h k f ns c p q a b bytes :
    matches (shape Alias) bytes ->
    fntbl_entry client (impl_client_keywords_v api) -∗ cursor project 2 api -∗
    live_argument receiver h (Some tuple) -∗ live_argument receiver k (Some dictionary) -∗
    name f bytes -∗ keyword_names ns (labels Alias) -∗ va_cursor project c [p;q] -∗
    cells [p;q] [a;b] -∗ runtime (initial Alias) None -∗
    WP keyword_call cursor_pointer client (h,k,f,ns,c,[p;q]) {{ v,
      live_argument receiver h (Some tuple) ∗ live_argument receiver k (Some dictionary) ∗
      name f bytes ∗ keyword_names ns (labels Alias) ∗ va_cursor project c [p;q] ∗
      expected Alias [p;q] [a;b] v }}.
  Proof.
    iIntros (Hbytes) "#Hfn #Hapi Ht Hd Hf Hns Hc Hp Hw".
    iPoseProof (wp_dynamic_list _ _ _ _ _ project 2 _ _ with "Hfn Hapi") as "#Hclient".
    iApply (wp_scenario cursor_pointer (va_cursor project) Alias client h k f ns c
      [p;q] [a;b] bytes Hbytes eq_refl with "Hclient Ht Hd Hf Hns Hc Hp Hw").
  Qed.
End Examples.
