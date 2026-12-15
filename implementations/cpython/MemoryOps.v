From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Stack.
From SnakeEyes.CPython Require Import MemoryCode MemoryTable MemoryDispatch MemoryFrame MemoryLimit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Operations.
  Context `{!refinedcG Σ}.

  (* The callback receives the exact ABI arguments plus the context
     loaded from its domain. Oversized requests never enter it. *)
  Definition memory_request n tbl op args (Φ : val -> iProp Σ) : iProp Σ :=
    if decide (n > max_int i64) then Φ (val_of_loc NULL_loc) else
      (WP Call (Val (mem_callback tbl op)) (Val (mem_context tbl) :: args) {{ Φ }})%I.

  Lemma wp_domain_malloc rt d tbl api v n Φ :
    val_to_Z v u64 = Some n ->
    fntbl_entry api (memory_body rt d MallocOp) -∗ ▷ slots rt d tbl MallocOp -∗
    memory_request n tbl MallocOp [Val v] Φ -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hslots Hrequest". have Hlen := val_to_Z_length _ _ _ Hv.
    iEval (rewrite memory_shared_body) in "Hapi".
    iApply (wp_call (val_of_loc api) [v] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iExists (λ r, (a ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "[Ha Hpost]". by iFrame. }
      fold (memory_blocks rt d MallocOp [("size", val_of_loc a)]).
      memory_jump. wps_bind. iApply (wp_size_excess _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
      iEval (rewrite /memory_request) in "Hrequest".
      destruct (decide (n > max_int i64)) as [Hbig|Hsmall].
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        memory_jump. iApply wps_return. iFrame "Hrequest". by iApply (forget_int _ _ _ _ Ha Hv with "Ha").
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        memory_jump. memory_jump. wps_bind.
        iApply (wp_through_allocator _ _ _ _ [(use{IntOp u64} (Val a))%E] with "Hslots").
        rewrite /remaining_args /=.
        iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
        iApply (wp_wand with "Hrequest"). iIntros (r) "Hpost". iApply wps_return.
        iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma wp_domain_calloc rt d tbl api u v n k Φ :
    val_to_Z u u64 = Some n -> val_to_Z v u64 = Some k ->
    fntbl_entry api (memory_body rt d CallocOp) -∗ ▷ slots rt d tbl CallocOp -∗
    memory_request (n * k) tbl CallocOp [Val u;Val v] Φ -∗
    WP Call (Val api) [Val u;Val v] {{ Φ }}.
  Proof.
    iIntros (Hu Hv) "Hapi Hslots Hrequest".
    have Hlen := val_to_Z_length _ _ _ Hu. have Hlen' := val_to_Z_length _ _ _ Hv.
    iEval (rewrite memory_shared_body) in "Hapi".
    iApply (wp_call (val_of_loc api) [u;v] with "Hapi").
    - apply val_to_of_loc.
    - do 2 (constructor; first done). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ r, (a ↦|it_layout u64| ∗ b ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & Hpost)". by iFrame. }
      fold (memory_blocks rt d CallocOp [("nelem", val_of_loc a); ("elsize", val_of_loc b)]).
      memory_jump. wps_bind. iApply (wp_product_excess _ _ _ _ _ _ _ Ha Hb Hu Hv with "Ha Hb").
      iIntros "Ha Hb". iEval (rewrite /memory_request) in "Hrequest".
      destruct (decide (n * k > max_int i64)) as [Hbig|Hsmall].
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        memory_jump. iApply wps_return.
        iPoseProof (forget_int _ _ _ _ Ha Hu with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb". by iFrame.
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        memory_jump. memory_jump. wps_bind.
        iApply (wp_through_allocator _ _ _ _
          [(use{IntOp u64} (Val a))%E; (use{IntOp u64} (Val b))%E] with "Hslots").
        rewrite /remaining_args /=.
        iApply (wp_int_local _ _ _ _ _ Ha Hu with "Ha"). iIntros "Ha".
        iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
        iApply (wp_wand with "Hrequest"). iIntros (r) "Hpost". iApply wps_return.
        iPoseProof (forget_int _ _ _ _ Ha Hu with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wp_domain_realloc rt d tbl api (p : loc) v n Φ :
    val_to_Z v u64 = Some n ->
    fntbl_entry api (memory_body rt d ReallocOp) -∗ ▷ slots rt d tbl ReallocOp -∗
    memory_request n tbl ReallocOp [Val p;Val v] Φ -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hslots Hrequest".
    have Hlen := val_to_Z_length _ _ _ Hv.
    iEval (rewrite memory_shared_body) in "Hapi".
    iApply (wp_call (val_of_loc api) [val_of_loc p;v] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [done|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ r, (a ↦|void*| ∗ b ↦|it_layout u64| ∗ Φ r)%I).
      iSplitL; last first. { iIntros (r) "(Ha & Hb & Hpost)". by iFrame. }
      fold (memory_blocks rt d ReallocOp [("ptr", val_of_loc a); ("new_size", val_of_loc b)]).
      memory_jump. wps_bind. iApply (wp_size_excess _ _ _ _ Hb Hv with "Hb").
      iIntros "Hb". iEval (rewrite /memory_request) in "Hrequest".
      destruct (decide (n > max_int i64)) as [Hbig|Hsmall].
      + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
        memory_jump. iApply wps_return.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb". by iFrame.
      + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        memory_jump. memory_jump. wps_bind.
        iApply (wp_through_allocator _ _ _ _
          [(use{PtrOp} (Val a))%E; (use{IntOp u64} (Val b))%E] with "Hslots").
        rewrite /remaining_args /=.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_int_local _ _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
        iApply (wp_wand with "Hrequest"). iIntros (r) "Hpost". iApply wps_return.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb". by iFrame.
  Qed.

  Lemma wp_domain_free rt d tbl api (p : loc) (P : iProp Σ) :
    fntbl_entry api (memory_body rt d FreeOp) -∗ ▷ slots rt d tbl FreeOp -∗
    WP Call (Val (mem_free tbl)) [Val (mem_context tbl);Val p] {{ _, P }} -∗
    WP call_ptr api p {{ _, P }}.
  Proof.
    iIntros "Hapi Hslots Hrequest". iEval (rewrite memory_shared_body) in "Hapi".
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst. inversion Hrest; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iExists (λ _, (a ↦|void*| ∗ P)%I).
      iSplitL; last first. { iIntros (r) "[Ha Hpost]". by iFrame. }
      fold (memory_blocks rt d FreeOp [("ptr", val_of_loc a)]).
      memory_jump. wps_bind.
      iApply (wp_through_allocator _ _ _ _ [(use{PtrOp} (Val a))%E] with "Hslots").
      rewrite /remaining_args /=.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hrequest"). iIntros (r) "HP".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.
End Operations.
