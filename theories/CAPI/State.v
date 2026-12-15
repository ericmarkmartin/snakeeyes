From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception Errors State ExceptionStack.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.State.
From SnakeEyes.CAPI Require Import Unary Reference Binding.

Inductive source := Pending | Handled.

Definition call_parts (api a b c : loc) := Call (Val api) [Val a; Val b; Val c].

Section TripleBinding.
  Context `{!refinedcG Σ}.
  Local Notation values := (loc * loc * loc)%type.

  Definition triple_result (p q r : loc) (Φ : values -> iProp Σ) : iProp Σ :=
    (∃ a b c, p ↦ val_of_loc a ∗ q ↦ val_of_loc b ∗ r ↦ val_of_loc c ∗ Φ (a,b,c))%I.

  (* The output-only and in-out entry points share a result layout.
     The three writable cells can contain aliased object addresses. *)
  Definition fetch_binding (api : loc) : binding Σ unit values.
  Proof.
    refine {| run := λ _ Φ, (∀ p q r, p ↦|void*| -∗ q ↦|void*| -∗ r ↦|void*| -∗
      WP call_parts api p q r {{ _, triple_result p q r Φ }})%I |}.
    iIntros (arg Φ Ψ) "H Hk". iIntros (p q r) "Hp Hq Hr".
    iApply (wp_wand with "(H Hp Hq Hr)"). iIntros (_) "H".
    iDestruct "H" as (a b c) "(Hp & Hq & Hr & H)".
    iExists a,b,c. iFrame. by iApply "Hk".
  Defined.

  Definition normalize_binding (api : loc) : binding Σ values values.
  Proof.
    refine {| run := λ v Φ, (∀ p q r, p ↦ val_of_loc v.1.1 -∗ q ↦ val_of_loc v.1.2 -∗
      r ↦ val_of_loc v.2 -∗ WP call_parts api p q r {{ _, triple_result p q r Φ }})%I |}.
    iIntros (arg Φ Ψ) "H Hk". iIntros (p q r) "Hp Hq Hr".
    iApply (wp_wand with "(H Hp Hq Hr)"). iIntros (_) "H".
    iDestruct "H" as (a b c) "(Hp & Hq & Hr & H)".
    iExists a,b,c. iFrame. by iApply "Hk".
  Defined.

  Definition consume_binding api : binding Σ values unit :=
    projected_binding (λ v : values, call_parts api v.1.1 v.1.2 v.2) (λ _, tt).
End TripleBinding.

Section State.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : state_model W O E.
  Let view := exceptions (errors model).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition get_handled_spec (api : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ WP Call (Val api) []
      {{ v, optional_ref owned_ref (instance view <$> handled view w) v ∗ runtime w err }})%I.

  Definition set_handled_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj next w err, ⌜handler_input view w obj next⌝ -∗
      live_argument receiver p obj -∗ runtime w err -∗ WP call_ptr api p
      {{ _, live_argument receiver p obj ∗ ∃ after,
        ⌜change_handler model next w err after⌝ ∗ runtime after err }})%I.

  Definition triple_refs parts a b c : iProp Σ :=
    (optional_ref owned_ref (exc_type parts) (val_of_loc a) ∗
     optional_ref owned_ref (exc_value parts) (val_of_loc b) ∗
     optional_ref owned_ref (exc_trace parts) (val_of_loc c))%I.

  Definition stored_parts (p q r : loc) parts : iProp Σ :=
    (∃ a b c, p ↦ val_of_loc a ∗ q ↦ val_of_loc b ∗ r ↦ val_of_loc c ∗
      triple_refs parts a b c)%I.

  Definition snapshot src w err :=
    match src with Pending => pending_parts view w err | Handled => handled_parts view w end.

  Definition fetch_spec src (api : loc) : iProp Σ :=
    (□ ∀ p q r w err, p ↦|void*| -∗ q ↦|void*| -∗ r ↦|void*| -∗ runtime w err -∗
      WP call_parts api p q r {{ _,
        stored_parts p q r (snapshot src w err) ∗
        runtime w (if src is Pending then None else err) }})%I.

  (* Restore a normalized triple whose type and traceback still agree
     with the saved instance. All three references are transferred. *)
  Definition restore_spec (api : loc) : iProp Σ :=
    (□ ∀ a b c w old saved, triple_refs (pending_parts view w saved) a b c -∗ runtime w old -∗
      WP call_parts api a b c {{ _, ∃ after,
        ⌜clear_effect (release_pending model saved) old w after⌝ ∗ runtime after saved }})%I.

  Definition set_info_spec (api : loc) : iProp Σ :=
    (□ ∀ a b c parts next w err, ⌜handler_input view w (exc_value parts) next⌝ -∗
      triple_refs parts a b c -∗ runtime w err -∗ WP call_parts api a b c
      {{ _, ∃ after, ⌜set_info model parts next w err after⌝ ∗ runtime after err }})%I.

  Definition normalize_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r parts w, ⌜valid_input model w parts⌝ -∗
      stored_parts p q r parts -∗ runtime w None -∗ WP call_parts api p q r
      {{ _, ∃ result after, ⌜normalize_parts model parts w result after⌝ ∗
        stored_parts p q r result ∗ runtime after None }})%I.

  Definition field_ref obj (p : loc) :=
    Iris.Reference.optional_owned pointer_value owned_ref obj (val_of_loc p).

  Lemma triple_refs_equiv parts a b c :
    triple_refs parts a b c ⊣⊢ Iris.State.triple_refs field_ref parts (a,b,c).
  Proof. rewrite /triple_refs !optional_ref_equiv. done. Qed.

  Lemma get_handled_spec_equiv api :
    get_handled_spec api ⊣⊢ Iris.State.get_handled_spec model runtime
      (Iris.Reference.optional_owned pointer_value owned_ref)
      (projected_binding (λ _ : unit, Call (Val api) []) id).
  Proof. done. Qed.

  Lemma set_handled_spec_equiv api :
    set_handled_spec api ⊣⊢ Iris.State.set_handled_spec model runtime
      (live_argument receiver) (projected_binding (call_ptr api) (λ _, tt)).
  Proof. done. Qed.

  Lemma fetch_spec_equiv src api :
    fetch_spec src api ⊣⊢ Iris.State.fetch_spec runtime field_ref
      (snapshot src) (λ err, if src is Pending then None else err) (fetch_binding api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (w err) "Hw". iIntros (p q r) "Hp Hq Hr".
      iApply (wp_wand with "(Hapi Hp Hq Hr Hw)"). iIntros (_) "[H Hw]".
      iDestruct "H" as (a b c) "(Hp & Hq & Hr & Hrefs)".
      iExists a,b,c. rewrite -triple_refs_equiv. by iFrame.
    - iIntros "#Hapi !>" (p q r w err) "Hp Hq Hr Hw".
      iPoseProof ("Hapi" with "Hw") as "H".
      iApply (wp_wand with "(H Hp Hq Hr)"). iIntros (_) "H".
      iDestruct "H" as (a b c) "(Hp & Hq & Hr & Hrefs & Hw)".
      iFrame "Hw". iExists a,b,c. rewrite triple_refs_equiv. by iFrame.
  Qed.

  Lemma fetch_pending_spec_equiv api :
    fetch_spec Pending api ⊣⊢
    Iris.State.fetch_pending_spec model runtime field_ref (fetch_binding api).
  Proof. exact (fetch_spec_equiv Pending api). Qed.

  Lemma get_info_spec_equiv api :
    fetch_spec Handled api ⊣⊢ Iris.State.get_info_spec model runtime field_ref (fetch_binding api).
  Proof. exact (fetch_spec_equiv Handled api). Qed.

  Lemma restore_spec_equiv api :
    restore_spec api ⊣⊢ Iris.State.restore_spec model runtime field_ref (consume_binding api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" ([[a b] c] w old saved) "Hrefs Hw".
      iApply ("Hapi" $! a b c w old saved with "[Hrefs] Hw"). by rewrite triple_refs_equiv.
    - iIntros "#Hapi !>" (a b c w old saved) "Hrefs Hw".
      iApply ("Hapi" $! (a,b,c) w old saved with "[Hrefs] Hw"). by rewrite -triple_refs_equiv.
  Qed.

  Lemma set_info_spec_equiv api :
    set_info_spec api ⊣⊢ Iris.State.set_info_spec model runtime field_ref (consume_binding api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" ([[a b] c] parts next w err Hnext) "Hrefs Hw".
      iApply ("Hapi" $! a b c parts next w err with "[//] [Hrefs] Hw"). by rewrite triple_refs_equiv.
    - iIntros "#Hapi !>" (a b c parts next w err Hnext) "Hrefs Hw".
      iApply ("Hapi" $! (a,b,c) parts next w err with "[//] [Hrefs] Hw"). by rewrite -triple_refs_equiv.
  Qed.

  Lemma normalize_spec_equiv api :
    normalize_spec api ⊣⊢ Iris.State.normalize_spec model runtime field_ref (normalize_binding api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" ([[a b] c] parts w Hvalid) "Hrefs Hw". iIntros (p q r) "Hp Hq Hr".
      iPoseProof ("Hapi" $! p q r parts w with "[//] [Hp Hq Hr Hrefs] Hw") as "H".
      { iExists a,b,c. rewrite triple_refs_equiv. by iFrame. }
      iApply (wp_wand with "H"). iIntros (_) "H".
      iDestruct "H" as (result after Hnorm) "[Hslots Hw]".
      iDestruct "Hslots" as (d e f) "(Hp & Hq & Hr & Hrefs)".
      iExists d,e,f. iFrame "Hp Hq Hr". iExists result,after. rewrite -triple_refs_equiv.
      by iFrame.
    - iIntros "#Hapi !>" (p q r parts w Hvalid) "Hslots Hw".
      iDestruct "Hslots" as (a b c) "(Hp & Hq & Hr & Hrefs)".
      iPoseProof ("Hapi" $! (a,b,c) parts w with "[//] [Hrefs] Hw") as "H".
      { by rewrite -triple_refs_equiv. }
      iApply (wp_wand with "(H Hp Hq Hr)"). iIntros (_) "H".
      iDestruct "H" as (d e f) "(Hp & Hq & Hr & H)".
      iDestruct "H" as (result after Hnorm) "[Hrefs Hw]".
      iExists result,after. iFrame "Hw". iSplit; first done.
      iExists d,e,f. rewrite triple_refs_equiv. by iFrame.
  Qed.

  Lemma wp_roundtrip_calls fetch restore p q r w err :
    fetch_spec Pending fetch -∗ restore_spec restore -∗
    p ↦|void*| -∗ q ↦|void*| -∗ r ↦|void*| -∗ runtime w err -∗
    WP call_parts fetch p q r {{ _, ∃ a b c, p ↦ val_of_loc a ∗ q ↦ val_of_loc b ∗
      r ↦ val_of_loc c ∗ WP call_parts restore a b c {{ _, runtime w err }} }}.
  Proof.
    rewrite fetch_pending_spec_equiv restore_spec_equiv. iIntros "Hfetch Hrestore Hp Hq Hr Hw".
    iPoseProof (Iris.State.run_roundtrip model runtime field_ref (fetch_binding fetch)
      (consume_binding restore) w err with "Hfetch Hrestore Hw") as "H".
    by iApply ("H" with "Hp Hq Hr").
  Qed.

  Lemma wp_normalize_empty api p q r w :
    normalize_spec api -∗ stored_parts p q r empty_triple -∗ runtime w None -∗
    WP call_parts api p q r {{ _, stored_parts p q r empty_triple ∗ runtime w None }}.
  Proof.
    rewrite normalize_spec_equiv. iIntros "Hapi Hslots Hw".
    iDestruct "Hslots" as (a b c) "(Hp & Hq & Hr & Hrefs)".
    iPoseProof (Iris.State.run_normalize_empty model runtime field_ref (normalize_binding api)
      (a,b,c) w with "Hapi [Hrefs] Hw") as "H"; first by rewrite -triple_refs_equiv.
    iApply (wp_wand with "(H Hp Hq Hr)"). iIntros (_) "H".
    iDestruct "H" as (d e f) "(Hp & Hq & Hr & Hrefs & $)".
    iExists d,e,f. rewrite triple_refs_equiv. by iFrame.
  Qed.

  Definition change_post :=
    Iris.State.change_post model runtime (live_argument receiver) (optional_ref owned_ref).

  Lemma wp_change_handled_calls set get p obj next w err :
    handler_input view w obj next ->
    set_handled_spec set -∗ get_handled_spec get -∗ live_argument receiver p obj -∗
    runtime w err -∗ WP call_ptr set p {{ _,
      WP Call (Val get) [] {{ change_post p obj next w err }} }}.
  Proof.
    intros Hnext. rewrite set_handled_spec_equiv get_handled_spec_equiv.
    exact (Iris.State.run_change_handled model runtime (live_argument receiver)
      (optional_ref owned_ref) (projected_binding (call_ptr set) (λ _, tt))
      (projected_binding (λ _ : unit, Call (Val get) []) id) p obj next w err Hnext).
  Qed.

  Lemma changed_inherited frames s p obj w err v :
    reflects_handlers model frames -> frames w = push_frame None s ->
    change_post p obj None w err v -∗
    live_argument receiver p obj ∗ optional_ref owned_ref (instance view <$> visible_handler s) v ∗
      ∃ after, ⌜change_handler model None w err after⌝ ∗ runtime after err.
  Proof.
    exact (Iris.State.inherited_handler model runtime (live_argument receiver)
      (optional_ref owned_ref) frames s p obj w err v).
  Qed.
End State.
