From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DictWalk DictStorage GraphCursor GraphKeywords.
From SnakeEyes.CAPI Require Import Unary DictWalk.
From SnakeEyes.Examples.DictWalk Require Import Code Proof.

Section Validation.
  Context `{!refinedcG Σ, Countable Id}.
  Local Notation state := (dictionary_world Id).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable unicode : Id -> bool.
  Variables invalid internal : Id.
  Local Notation model := (readings unicode invalid internal).
  Local Notation answer := (verdict unicode invalid internal).
  Local Notation inputs client api p x w :=
    (fntbl_entry client (impl_client_validate_keywords api) ∗
     keyword_spec model runtime receiver api ∗ receiver p x ∗ runtime w None)%I.

  Lemma wp_verdict client api p x w :
    inputs client api p x w -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v i32 = Some (encode_result (λ _ : unit, 1) 0 (answer w x)).1⌝ ∗
      receiver p x ∗ runtime w (pending (answer w x)) }}.
  Proof.
    iIntros "(Hfn & Hapi & Hp & Hw)".
    iPoseProof (wp_validate model runtime receiver client api with "Hfn Hapi") as "#H".
    iApply (wp_wand with "(H Hp Hw)").
    iIntros (v) "Hpost". iDestruct "Hpost" as (out Hv after Hrun) "[Hp Hw]".
    apply (verdict_at unicode invalid internal w x) in Hrun as [-> ->]. by iFrame.
  Qed.

  Lemma wp_strings client api p x w xs :
    stored_cells w x = Some xs ->
    (forall k v, (k,v) ∈ live_entries xs -> string_key unicode w k = true) ->
    inputs client api p x w -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗ receiver p x ∗ runtime w None }}.
  Proof.
    intros Hx Hkeys. pose proof (wp_verdict client api p x w) as Hwp.
    by rewrite (accepted unicode invalid internal w x xs Hx Hkeys) in Hwp.
  Qed.

  (* Both failures encode zero. The receiver and the first non-string
     key determine which exception object is installed. *)
  Lemma wp_invalid_key client api p x w xs before key item after :
    stored_cells w x = Some xs ->
    live_entries xs = before ++ (key,item) :: after ->
    keys_match model w before = true -> string_key unicode w key = false ->
    inputs client api p x w -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      receiver p x ∗ runtime w (Some invalid) }}.
  Proof.
    intros Hx Hsplit Hbefore Hkey.
    have Hbad : keys_match model w (live_entries xs) = false.
    { apply rejects. by exists before,key,item,after. }
    pose proof (wp_verdict client api p x w) as Hwp.
    by rewrite /verdict Hx Hbad in Hwp.
  Qed.

  Lemma wp_not_dictionary client api p x w :
    stored_cells w x = None -> inputs client api p x w -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      receiver p x ∗ runtime w (Some internal) }}.
  Proof.
    intros Hx. pose proof (wp_verdict client api p x w) as Hwp.
    by rewrite /verdict Hx in Hwp.
  Qed.
End Validation.
