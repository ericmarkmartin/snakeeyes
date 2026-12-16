From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Thread ReferenceWrappers InitCode InitFrame.

Local Open Scope string_scope.
Local Open Scope list_scope.

Definition init_guard (a : loc) :=
  (if{IntOp i32, Some "#1"}: BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a)) (Val NULL_loc)
    then Goto "#2" else Goto "#3")%E.

Definition worker_call d (i : item_arg) (a b c : loc) :=
  Call (Val (init_worker d i))
    ([@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b)] ++
      if i is Some _ then [@{expr} use{IntOp i64} (Val c)] else [])%E.

Definition init_error d (i : item_arg) :=
  let call := Call (Val (report_oom d)) [] in
  if i is Some _ then UnOp (CastOp PtrOp) PtrOp call else call.

Lemma init_code d i a b c :
  let blocks := init_blocks (init_body d i) "tp" i a b c in
  blocks !! "#0" = Some (init_guard a) /\
  blocks !! "#1" = Some (expr: (worker_call d i a b c); Return (use{PtrOp} (Val a)))%E /\
  blocks !! "#2" = Some (Return (init_error d i)) /\
  blocks !! "#3" = Some (Goto "#1").
Proof. by destruct i. Qed.

Section Init.
  Context `{!refinedcG Σ}.

  Lemma wp_worker_call d i a b c p h (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* -> has_count i ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc h -∗ count_local i c -∗
    (a ↦ val_of_loc p -∗ b ↦|void*| -∗
      (if i is Some _ then c ↦|it_layout i64| else emp) -∗
        WP init_call (init_worker d i) (val_of_loc p) h i {{ Φ }}) -∗
    WP worker_call d i a b c {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hi) "Ha Hb Hc Hnext". rewrite /worker_call.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    destruct i as [[u n]|]; last by iApply ("Hnext" with "Ha Hb []").
    iDestruct "Hc" as "[%Hc Hc]". simpl.
    iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
    iPoseProof (forget_int _ _ _ _ Hc Hi with "Hc") as "Hc".
    by iApply ("Hnext" with "Ha Hb Hc").
  Qed.

  Lemma wp_init_error d i (Q : iProp Σ) :
    WP Call (Val (report_oom d)) [] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ Q }} -∗
    WP init_error d i {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ Q }}.
  Proof.
    iIntros "Hcall". destruct i; last done.
    rewrite /init_error. iApply wp_operand. iApply (wp_wand with "Hcall").
    iIntros (r) "[%Hr HQ]". iApply (wp_cast_loc _ _ _ _ Hr). iNext. by iFrame.
  Qed.

  Definition init_request d i p h (Q : iProp Σ) : iProp Σ :=
    (if decide (p = NULL_loc) then
        WP Call (Val (report_oom d)) [] {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗ Q }}
     else loc_in_bounds p 0 ∗ WP init_call (init_worker d i) (val_of_loc p) h i {{ _, Q }})%I.

  (* The public initializer and allocating _PyObject_New family share
     the same three return blocks, even though one uses a parameter
     and the other a just-written local for the pointer. *)
  Lemma wps_init_tail d i a b c blocks v p h (Q : iProp Σ) :
    blocks !! "#1" = Some (expr: (worker_call d i a b c); Return (use{PtrOp} (Val a)))%E ->
    blocks !! "#2" = Some (Return (init_error d i)) ->
    blocks !! "#3" = Some (Goto "#1") ->
    has_layout_loc a void* -> has_layout_loc b void* ->
    val_to_loc v = Some p -> has_count i ->
    a ↦ v -∗ b ↦ val_of_loc h -∗ count_local i c -∗ init_request d i p h Q -∗
    WPs (init_guard a) {{ blocks, init_post_frame i a b c (λ r, ⌜val_to_loc r = Some p⌝ ∗ Q) }}.
  Proof.
    iIntros (H1 H2 H3 Ha Hb Hv Hi) "Ha Hb Hc Hrequest". rewrite /init_guard. wps_bind.
    iApply wp_left_operand. iApply (wp_reference_load _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    rewrite /init_request. destruct (decide (p = NULL_loc)) as [->|Hnz].
    - iApply (wp_is_null _ _ Hv). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply wps_goto; first exact H2. iNext. wps_bind.
      iPoseProof (wp_init_error d i with "Hrequest") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "H". iApply wps_return.
      iPoseProof (forget_reference _ _ _ Ha Hv with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_count _ _ Hi with "Hc") as "Hc". by iFrame.
    - destruct (val_of_to_loc _ _ Hv) as [->|[_ Heq]]; last contradiction.
      iDestruct "Hrequest" as "[#Hbound Hworker]".
      iApply (wp_test_nonnull with "Hbound"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply wps_goto; first exact H3. iNext. iApply wps_goto; first exact H1. iNext.
      wps_bind. iApply (wp_worker_call _ _ _ _ _ _ _ _ Ha Hb Hi with "Ha Hb Hc").
      iIntros "Ha Hb Hc". iApply (wp_wand with "Hworker"). iIntros (r) "HQ".
      iApply wps_exprs. iApply step_fupd_intro => //. iNext.
      wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  (* Both legal encodings of a null input take the error branch. *)
  Lemma wp_public_init d api v p h i Q :
    val_to_loc v = Some p -> has_count i ->
    fntbl_entry api (init_body d i) -∗ init_request d i p h Q -∗
    WP init_call api v h i {{ r, ⌜val_to_loc r = Some p⌝ ∗ Q }}.
  Proof.
    iIntros (Hv Hi) "Hfn Hrequest".
    iApply (wp_init_frame "tp" _ _ _ _ _ _ _ with "Hfn");
      [by destruct i|by destruct i|by destruct i|exact Hv|done|].
    iIntros (a b c Ha Hb) "Ha Hb Hc".
    destruct (init_code d i a b c) as (H0 & H1 & H2 & H3).
    iApply wps_goto; first exact H0. iNext.
    by iApply (wps_init_tail _ _ _ _ _ _ _ _ _ _ H1 H2 H3 Ha Hb Hv Hi
      with "Ha Hb Hc Hrequest").
  Qed.
End Init.
