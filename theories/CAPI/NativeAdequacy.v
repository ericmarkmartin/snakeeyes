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

  Lemma initialize_native σ kind ls vs :
    alloc_new_blocks vacant_heap kind ls vs (st_heap σ) ->
    ⊢ |==> ∃ H : heapG Σ, @state_ctx Σ H σ ∗ @native_blocks Σ H kind ls vs ∗
      @native_functions_at Σ H (st_fntbl σ).
  Proof.
    iIntros (Ha).
    set h := to_heapUR ∅.
    iMod (own_alloc (● h ⋅ ◯ h)) as (γh) "[Hh _]".
    { apply auth_both_valid_discrete. split; done. }
    iMod (ghost_map_alloc_empty (V:=(Z * nat * alloc_kind))) as (γm) "Hm".
    iMod (ghost_map_alloc_empty (V:=bool)) as (γa) "Ha".
    iMod (ghost_map_alloc (st_fntbl σ)) as (γf) "[Hf Hentries]".
    set H := HeapG Σ _ γh _ γm _ γa _ γf.
    iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Ha with "[Hh Hm Ha]") as "[Hheap Hblocks]".
    { rewrite /heap_state_ctx /alloc_meta_ctx /to_alloc_meta_map /alloc_alive_ctx
        /to_alloc_alive_map /= !fmap_empty. by iFrame. }
    iExists H. iFrame "Hheap Hf Hblocks".
    iApply big_sepM_bupd. iApply (big_sepM_impl with "Hentries").
    iIntros "!>" (a f Hlookup) "H". rewrite fntbl_entry_eq.
    iExists a. iSplitR; first done. by iApply ghost_map_elem_persist.
  Qed.
End Initial.

Theorem native_adequacy Σ `{!nativePreG Σ} (e : runtime_expr) (σ : state) kind ls vs φ :
  alloc_new_blocks vacant_heap kind ls vs (st_heap σ) ->
  (∀ `{!refinedcG Σ}, native_blocks kind ls vs -∗ native_functions_at (st_fntbl σ) -∗
    WP e {{ observe_state φ }}) ->
  adequate (Λ:=c_lang) NotStuck e σ φ.
Proof.
  intros Ha Hwp. apply adequate_alt. intros threads τ [n [κ Hrun]]%erased_steps_nsteps.
  eapply (wp_strong_adequacy Σ c_lang NotStuck _ _ _ _ _ _ _ (λ _, 0%nat)); last exact Hrun.
  intros inv.
  iMod (initialize_native _ _ _ _ Ha) as (Hheap) "(Hσ & Hblocks & Hfns)".
  set G := RefinedCG Σ inv Hheap.
  iPoseProof (Hwp G with "Hblocks Hfns") as "Hwp".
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
