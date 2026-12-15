From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed Construction SequenceStorage
  TupleView BuilderOutcome.
From SnakeEyes.CAPI Require Import Unary Ternary Reference Status Construction.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Section Fill.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.

  (* Release is observable before the error is installed. The incoming
     reference is consumed even if this slot is out of bounds. *)
  Lemma wp_reject_index family client api p i q x slots n y w :
    val_to_Z i ssize_t = Some n -> at_index slots n = None ->
    fntbl_entry client (setter family api) -∗
    fill_spec model runtime owned building family api -∗ building family p x slots -∗
    optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None -∗
    WP call_three client p i q {{ v, building family p x slots ∗
      ⌜val_to_Z v i32 = Some (-1)⌝ ∗ ∃ why e mid after,
      ⌜slot_error family slots why ∧ release_item (arrays model) y w mid ∧
        build_error model why mid e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hmiss) "Hfn Hset Hb Hy Hw".
    iPoseProof (wp_fill model runtime owned building family client api with "Hfn Hset") as "#H".
    iPoseProof ("H" $! p i q x slots n y w with "[//] Hb Hy Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (updated out after Hfill) "[Hb Hresult]".
    destruct (fill_bad_index model _ _ _ _ _ _ _ _ _ Hmiss Hfill)
      as (-> & why & e & mid & -> & Hwhy & Hdrop & Herror).
    iDestruct "Hresult" as "[$ Hw]". iFrame "Hb". iExists why, e, mid, after. by iFrame.
  Qed.

  Lemma wp_replace_item family client api p i q x slots n y old w :
    val_to_Z i ssize_t = Some n -> at_index slots n = Some (Some old) ->
    fntbl_entry client (setter family api) -∗
    fill_spec model runtime owned building family api -∗ building family p x slots -∗
    optional_ref owned (Some y) (val_of_loc q) -∗ runtime w None -∗
    WP call_three client p i q {{ v, building family p x (replace_at slots n (Some y)) ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ ∃ mid after,
      ⌜install model family x (replace_at slots n (Some y)) w mid ∧
        release_item (arrays model) old mid after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hi Hold) "Hfn Hset Hb Hy Hw".
    iPoseProof (wp_fill model runtime owned building family client api with "Hfn Hset") as "#H".
    iPoseProof ("H" $! p i q x slots n y w with "[//] Hb Hy Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (updated out after Hfill) "[Hb Hresult]".
    destruct (fill_displaced model _ _ _ _ _ _ _ _ _ _ Hold Hfill)
      as (-> & -> & mid & Hinstall & Hdrop).
    iDestruct "Hresult" as "[$ Hw]". iFrame "Hb". iExists mid, after. by iFrame.
  Qed.
End Fill.

Section Singleton.
  Context `{!refinedcG Σ, Countable Id}.
  Context {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable runtime : sequence_world Id -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable building : array_kind -> loc -> Id -> list (option Id) -> iProp Σ.
  Local Notation model := (storage_construction effects).

  (* The fresh storage profile exposes the precise tuple graph after a
     successful call. Allocation failure may change the world. *)
  Lemma wp_singleton_tuple client make set_item retain q y w :
    fntbl_entry client (make_one TuplePayload make set_item retain) -∗
    create_spec model runtime building TuplePayload make -∗
    fill_spec model runtime owned building TuplePayload set_item -∗
    newref_spec runtime receiver owned retain -∗
    publish model runtime owned building -∗ live_argument receiver q (Some y) -∗
    runtime w None -∗
    WP call_ptr client q {{ v, live_argument receiver q (Some y) ∗ ∃ after,
      (∃ x, optional_ref owned (Some x) v ∗ runtime after None ∗
        ⌜sequence_heap w !! x = None ∧ read_tuple (sequence_heap after) x = Some [y] ∧
           live (sequence_heap after) y⌝) ∨
      (∃ e, optional_ref owned None v ∗ runtime after (Some e) ∗
        ⌜on_build_error effects AllocationFailed w e after⌝) }}.
  Proof.
    iIntros "Hfn Hmake Hset Hretain Hpub Hy Hw".
    iPoseProof (wp_one model runtime receiver owned building TuplePayload client make
      set_item retain q y w with "Hfn Hmake Hset Hretain Hpub Hy Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as ([x|e] after Hbuild) "[Hv Hw]".
    - iExists after. iLeft. iExists x. iFrame.
      destruct (singleton_success effects _ _ _ _ _ Hbuild) as (Hfresh & _ & _ & Hlive & _).
      iPureIntro. split; first done. split; [by eapply singleton_tuple|done].
    - iExists after. iRight. iExists e. iFrame. iPureIntro. by eapply singleton_failure.
  Qed.
End Singleton.
