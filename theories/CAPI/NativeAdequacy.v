From iris.program_logic Require Import adequacy.
From iris.algebra Require Import auth gmap.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.

(* Adequacy for a Caesium expression with argument storage already
   allocated. Keep the final C state available to the postcondition,
   so a client can observe writes as well as a return value. *)
Class nativePreG Σ := NativePreG {
  native_inv :: invGpreS Σ;
  native_heap :: inG Σ (authR heapUR);
  native_metadata :: ghost_mapG Σ alloc_id (Z * nat * alloc_kind);
  native_alive :: ghost_mapG Σ alloc_id bool;
  native_functions :: ghost_mapG Σ addr function
}.

Definition nativeΣ : gFunctors :=
  #[invΣ;
    GFunctor (constRF (authR heapUR));
    ghost_mapΣ alloc_id (Z * nat * alloc_kind);
    ghost_mapΣ alloc_id bool;
    ghost_mapΣ addr function].
Global Instance subG_nativePreG {Σ} : subG nativeΣ Σ → nativePreG Σ.
Proof. solve_inG. Qed.

Definition vacant_heap : heap_state := {| hs_heap := ∅; hs_allocs := ∅ |}.

Section Resources.
  Context `{!heapG Σ}.

  Definition native_blocks kind ls vs :=
    ([∗ list] l; v ∈ ls; vs, l ↦ v ∗ freeable l (length v) kind)%I.

  Definition native_functions_at (fns : gmap addr function) :=
    ([∗ map] a ↦ f ∈ fns, fntbl_entry (fn_loc a) f)%I.

  Definition observe_state (φ : val -> state -> Prop) (v : val) :=
    (∀ σ, state_ctx σ -∗ ⌜φ v σ⌝)%I.
End Resources.

Section Initial.
  Context {Σ : gFunctors} `{!nativePreG Σ}.


  (* Existing blocks and retired allocation identities remain in the
     authority. Only the additional blocks are handed to the proof. *)
  Lemma initialize_from base σ kind ls vs :
    heap_state_invariant base ->
    alloc_new_blocks base kind ls vs (st_heap σ) ->
    ⊢ |==> ∃ H : heapG Σ, @state_ctx Σ H σ ∗ @native_blocks Σ H kind ls vs ∗
      @native_functions_at Σ H (st_fntbl σ).
  Proof.
    iIntros (Hinv Ha).
    iMod (own_alloc (● to_heapUR base.(hs_heap))) as (γh) "Hh".
    { apply auth_auth_valid. apply to_heapUR_valid. }
    iMod (ghost_map_alloc (to_alloc_meta_map base.(hs_allocs))) as (γm) "[Hm _]".
    iMod (ghost_map_alloc (to_alloc_alive_map base.(hs_allocs))) as (γa) "[Ha _]".
    iMod (ghost_map_alloc (st_fntbl σ)) as (γf) "[Hf Hentries]".
    set H := HeapG Σ _ γh _ γm _ γa _ γf.
    iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "[Hh Hm Ha]") as "[Hheap Hblocks]".
    { rewrite /heap_state_ctx /alloc_meta_ctx /alloc_alive_ctx. by iFrame. }
    iExists H. iFrame "Hheap Hf Hblocks".
    iApply big_sepM_bupd. iApply (big_sepM_impl with "Hentries").
    iIntros "!>" (a f Hlookup) "H". rewrite fntbl_entry_eq.
    iExists a. iSplitR; first done. by iApply ghost_map_elem_persist.
  Qed.

  Lemma vacant_valid : heap_state_invariant vacant_heap.
  Proof.
    unfold heap_state_invariant, heap_state_heap_cell_in_range_alloc,
      heap_state_heap_cell_alloc_alive, heap_state_alloc_in_range,
      heap_state_alloc_disjoint, heap_state_alloc_alive_in_heap.
    split_and!; intros; simpl in *; simplify_map_eq.
  Qed.

  Lemma initialize_native σ kind ls vs :
    alloc_new_blocks vacant_heap kind ls vs (st_heap σ) ->
    ⊢ |==> ∃ H : heapG Σ, @state_ctx Σ H σ ∗ @native_blocks Σ H kind ls vs ∗
      @native_functions_at Σ H (st_fntbl σ).
  Proof. apply initialize_from, vacant_valid. Qed.
End Initial.

(* A binding can assemble resources for the callee and its callers in
   one state interpretation. The final observation still concerns the
   actual state of each terminating Caesium execution. *)
Theorem native_adequacy_with Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state)
    (resources : heapG Σ -> iProp Σ) φ :
  (⊢ |==> ∃ H : heapG Σ, @state_ctx Σ H σ ∗ resources H) ->
  (∀ `{!refinedcG Σ}, resources refinedcG_gen_heapG -∗ WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ φ.
Proof.
  intros Hinit Hwp. apply adequate_alt. intros threads τ [n [κ Hrun]]%erased_steps_nsteps.
  eapply (wp_strong_adequacy Σ c_lang NotStuck _ _ _ _ _ _ _ (λ _, 0%nat)); last exact Hrun.
  intros inv.
  iMod Hinit as (Hheap) "[Hσ Hres]".
  set G := RefinedCG Σ inv Hheap.
  iPoseProof (Hwp G with "Hres") as "Hwp".
  iModIntro. iExists (λ σ _ _ _, state_ctx σ), [observe_state φ], (λ _, True%I),
    (λ _ _ _ _, fupd_intro _ _).
  simpl. iFrame "Hσ Hwp".
  iIntros (roots extra -> _ Hsafe) "Hτ Hposts _".
  iApply fupd_mask_intro_discard; first done.
  iSplit; last done.
  iDestruct (big_sepL2_cons_inv_r with "Hposts") as (v rest ->) "[Hpost Hrest]".
  iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
  iIntros (v' threads [= -> <-]). rewrite to_of_val.
  by iApply ("Hpost" with "Hτ").
Qed.

Theorem native_adequacy Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state) kind ls vs φ :
  alloc_new_blocks vacant_heap kind ls vs (st_heap σ) ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ φ.
Proof.
  intros Ha Hwp.
  eapply (native_adequacy_with Σ e σ (λ H, (@native_blocks Σ H kind ls vs ∗
    @native_functions_at Σ H (st_fntbl σ))%I)).
  - by apply initialize_native.
  - intros G. iIntros "[Hblocks Hfns]". by iApply (Hwp with "Hblocks Hfns").
Qed.

Definition bytes_at (p : loc) (data : val) (σ : state) :=
  heap_lookup_loc p data (λ lk, ∃ readers, lk = RSt readers) (hs_heap (st_heap σ)).

Section Readback.
  Context `{!heapG Σ}.

  Lemma native_entry fns a f :
    fns !! a = Some f ->
    native_functions_at fns -∗ fntbl_entry (fn_loc a) f.
  Proof. iIntros (Ha) "H". by iApply (big_sepM_lookup _ _ _ _ Ha with "H"). Qed.

  Lemma observe_bytes σ p q data :
    state_ctx σ -∗ p ↦{q} data -∗ ⌜bytes_at p data σ⌝.
  Proof.
    iIntros "[(_ & Hheap & _) _] Hbytes".
    iApply (heap_mapsto_lookup_q with "Hheap Hbytes"). by intros n; exists n.
  Qed.
End Readback.
