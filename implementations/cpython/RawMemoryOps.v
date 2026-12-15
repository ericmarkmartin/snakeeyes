From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack.
From SnakeEyes.CPython Require Import TypeChecks RawMemoryCode RawMemoryBlock RawMemoryGuard.

Local Open Scope string_scope.

Section Operations.
  Context `{!refinedcG Σ}.
  Implicit Types (ctx api libc p : loc) (Φ : val -> iProp Σ).

  Lemma wp__PyMem_RawMalloc ctx api libc v n Φ :
    val_to_Z v u64 = Some n ->
    fntbl_entry api (impl__PyMem_RawMalloc libc) -∗
    (∀ x, ⌜val_to_Z x u64 = Some (raw_extent n)⌝ -∗ WP Call (Val libc) [Val x] {{ Φ }}) -∗
    WP call_index api ctx v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hrequest". have Hlen := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc api) [val_of_loc ctx;v] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|c ? tail ? Hc Htail]; subst.
      inversion Htail as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Hc & Ha & _)".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iExists (λ r, (c ↦|void*| ∗ a ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "(Hc & Ha & Hpost)". by iFrame. }
      iApply (wps_raw_extent _ _ a v n with "Ha"); try done.
      iIntros (x Hx) "Ha". iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hx with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hrequest [//])"). iIntros (r) "Hpost". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ha Hx with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp__PyMem_RawRealloc ctx api libc p v n Φ :
    val_to_Z v u64 = Some n ->
    fntbl_entry api (impl__PyMem_RawRealloc libc) -∗
    (∀ x, ⌜val_to_Z x u64 = Some (raw_extent n)⌝ -∗ WP call_index libc p x {{ Φ }}) -∗
    WP Call (Val api) [Val ctx;Val p;Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hrequest". have Hlen := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc api) [val_of_loc ctx;val_of_loc p;v] with "Hapi").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|c ? tail ? Hc Htail]; subst.
      inversion Htail as [|b ? inner ? Hb Hinner]; subst.
      inversion Hinner as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Hc & Hb & Ha & _)".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iExists (λ r, (c ↦|void*| ∗ b ↦|void*| ∗ a ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "(Hc & Hb & Ha & Hpost)". by iFrame. }
      iApply (wps_raw_extent _ _ a v n with "Ha"); try done.
      iIntros (x Hx) "Ha". iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_int_local _ _ _ _ _ Ha Hx with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hrequest [//])"). iIntros (r) "Hpost". iApply wps_return.
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Ha Hx with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp__PyMem_RawCalloc ctx api libc u v n k Φ :
    val_to_Z u u64 = Some n -> val_to_Z v u64 = Some k ->
    fntbl_entry api (impl__PyMem_RawCalloc libc) -∗
    (∀ x y, ⌜val_to_Z x u64 = Some (raw_factor n k)⌝ -∗
      ⌜val_to_Z y u64 = Some (raw_factor k n)⌝ -∗ WP Call (Val libc) [Val x;Val y] {{ Φ }}) -∗
    WP Call (Val api) [Val ctx;Val u;Val v] {{ Φ }}.
  Proof.
    iIntros (Hu Hv) "Hapi Hrequest".
    have Hlen := val_to_Z_length _ _ _ Hu. have Hlen' := val_to_Z_length _ _ _ Hv.
    iApply (wp_call (val_of_loc api) [val_of_loc ctx;u;v] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. do 2 (constructor; first done). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|c ? tail ? Hc Htail]; subst.
      inversion Htail as [|b ? inner ? Hb Hinner]; subst.
      inversion Hinner as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Hc & Hb & Ha & _)".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iExists (λ r, (c ↦|void*| ∗ b ↦|it_layout u64| ∗ a ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "(Hc & Hb & Ha & Hpost)". by iFrame. }
      iApply (wps_raw_factors _ _ b a u v n k with "Hb Ha"); try done.
      iIntros (x y Hx Hy) "Hb Ha". iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hb Hx with "Hb"). iIntros "Hb".
      iApply (wp_int_local _ _ _ _ _ Ha Hy with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hrequest [//] [//])"). iIntros (r) "Hpost". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hb Hx with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Ha Hy with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp__PyMem_RawFree ctx api libc p (P : iProp Σ) :
    fntbl_entry api (impl__PyMem_RawFree libc) -∗
    WP call_ptr libc p {{ _, P }} -∗ WP call_pair api ctx p {{ _, P }}.
  Proof.
    iIntros "Hapi Hrequest".
    iApply (wp_type_pair_named "_unused_ctx" "ptr" with "Hapi"); [done|done|done|].
    iIntros (c a Hc Ha) "Hc Ha".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hrequest"). iIntros (r) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Operations.
