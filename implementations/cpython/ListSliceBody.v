From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize.
From SnakeEyes.CPython Require Import Fields ReserveCells ListSliceCode ListSliceFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record slice_vars := SliceVars {
  sv_result : loc; sv_item : loc; sv_fast : loc; sv_bytes : loc; sv_delta : loc;
  sv_vitem : loc; sv_stack : loc; sv_original : loc; sv_value : loc; sv_tail : loc;
  sv_recycle : loc; sv_count : loc; sv_index : loc
}.

Definition slice_addresses l :=
  [sv_result l; sv_item l; sv_fast l; sv_bytes l; sv_delta l; sv_vitem l; sv_stack l;
   sv_original l; sv_value l; sv_tail l; sv_recycle l; sv_count l; sv_index l].

Definition locked_blocks e f l := slice_blocks (slice_locked e) f (slice_addresses l).

Ltac locked_jump :=
  iApply wps_goto;
    [rewrite /locked_blocks /slice_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Body.
  Context `{!refinedcG Σ}.

  Definition locked_space e l := slice_locals (slice_locked e) (slice_addresses l).
  Definition locked_post e f l Φ :=
    slice_post (slice_locked e) f (slice_addresses l) (slice_status Φ).

  Definition slice_saved l :=
    (pointer_word (sv_recycle l) (sv_stack l) ∗ pointer_word (sv_fast l) NULL_loc ∗
      sv_vitem l ↦|void*| ∗ sv_value l ↦|void*|)%I.

  Definition slice_result l z :=
    (⌜has_layout_loc (sv_result l) (it_layout i32)⌝ ∗ sv_result l ↦ i2v z i32)%I.

  Definition slice_scratch l :=
    (sv_item l ↦|void*| ∗ sv_bytes l ↦|it_layout u64| ∗
      sv_stack l ↦|mk_array_layout void* 8| ∗ sv_tail l ↦|it_layout i64| ∗
      sv_index l ↦|it_layout i64|)%I.

  Definition slice_counts l :=
    (number (sv_count l) 0 ∗ number (sv_original l) 1 ∗ number (sv_delta l) (-1))%I.

  Lemma wp_locked_frame e p iv jv i j Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry (sl_locked e) (slice_locked e) -∗
    (∀ f l, ⌜slice_layout f⌝ -∗ slice_args_at f p iv jv -∗ locked_space e l -∗
      WPs Goto "#0" {{ locked_blocks e f l, locked_post e f l Φ }}) -∗
    WP slice_call (sl_locked e) p iv jv {{ slice_status Φ }}.
  Proof.
    iIntros (Hi Hj) "Hfn Hbody".
    iApply (wp_slice_frame (slice_locked e) _ _ _ _ _ _ _ eq_refl eq_refl Hi Hj with "Hfn").
    iIntros (f locals Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|r [|it [|fast [|b [|d [|items [|stack [|orig [|work [|tail [|buf [|n [|k [|? ?]]]]]]]]]]]]]];
      try discriminate.
    set l := SliceVars r it fast b d items stack orig work tail buf n k.
    by iApply ("Hbody" $! f l with "[] Hargs Hlocals").
  Qed.
End Body.
