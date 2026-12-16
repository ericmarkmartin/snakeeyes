From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result TuplePack.
From SnakeEyes.Iris Require Import ArgumentList.
From SnakeEyes.CAPI Require Import Nullary Unary Binary Stack Reference TuplePack.
From SnakeEyes.Examples.TuplePack Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W Id E : Type}.
  Variable m : tuple_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation spec := (pack_api m runtime receiver owned).
  Local Notation ref := (argument receiver).
  Local Notation result := (object_post runtime owned).

  Lemma wp_empty_call client api Φ :
    fntbl_entry client (impl_client_empty api) -∗
    WP pack_call api (i2v 0 ssize_t,[]) {{ Φ }} -∗ WP Call (Val client) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|]. iNext.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv". by iApply wps_return.
  Qed.

  Theorem wp_empty client api w :
    fntbl_entry client (impl_client_empty api) -∗ spec 0%nat api -∗ runtime w None -∗
    WP Call (Val client) [] {{ r, result (pack m [] w) r }}.
  Proof.
    iIntros "Hfn Hapi Hw". iApply (wp_empty_call with "Hfn").
    iPoseProof (wp_pack m runtime receiver owned 0%nat api (i2v 0 ssize_t) [] [] w
      eq_refl eq_refl (covers_self _) with "Hapi [] Hw") as "Hcall"; first by rewrite /borrowed_list /=.
    iApply (wp_wand with "Hcall"). iIntros (v) "[_ $]".
  Qed.

  Theorem wp_single client api p x w :
    fntbl_entry client (impl_client_single api) -∗ spec 1%nat api -∗ ref p x -∗ runtime w None -∗
    WP call_ptr client p {{ r, ref p x ∗ result (pack m [x] w) r }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cast_int _ _ (i2v 1 ssize_t) 1); [done|done|]. iNext.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_pack m runtime receiver owned 1%nat api (i2v 1 ssize_t) [(p,x)] _ w
      eq_refl eq_refl (covers_self _) with "Hapi [Hp] Hw") as "Hcall"; first by rewrite /borrowed_list /= right_id.
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hp Hr]".
    iEval (rewrite /borrowed_list /= right_id) in "Hp".
    iApply wps_return. iFrame "Hp Hr". by iApply (forget_pointer with "Ha").
  Qed.

  Theorem wp_pair_pack client api p q x y w :
    fntbl_entry client (impl_client_pair api) -∗ spec 2%nat api -∗
    ref p x -∗ ref q y -∗ runtime w None -∗
    WP call_pair client p q {{ r, ref p x ∗ ref q y ∗ result (pack m [x;y] w) r }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw". iApply (wp_pair with "Hfn").
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cast_int _ _ (i2v 2 ssize_t) 2); [done|done|]. iNext.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (wp_pack m runtime receiver owned 2%nat api (i2v 2 ssize_t) [(p,x);(q,y)] _ w
      eq_refl eq_refl (covers_self _) with "Hapi [Hp Hq] Hw") as "Hcall".
    { rewrite /borrowed_list /= right_id. by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hargs Hr]".
    iEval (rewrite /borrowed_list /= right_id) in "Hargs". iDestruct "Hargs" as "[Hp Hq]".
    iApply wps_return. iFrame "Hp Hq Hr". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Lemma wp_repeat_call client api p Φ :
    fntbl_entry client (impl_client_repeat api) -∗
    WP pack_call api (i2v 2 ssize_t,[p;p]) {{ Φ }} -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cast_int _ _ (i2v 2 ssize_t) 2); [done|done|]. iNext.
    do 2 (iApply (wp_ptr_local _ _ _ Ha with "Ha"); iIntros "Ha").
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iApply wps_return. iFrame "Hv". by iApply (forget_pointer with "Ha").
  Qed.

  (* A single incoming reference justifies reading the pointer twice. *)
  Theorem wp_repeat client api p x w :
    fntbl_entry client (impl_client_repeat api) -∗ spec 2%nat api -∗
    ref p x -∗ runtime w None -∗
    WP call_ptr client p {{ r, ref p x ∗ result (pack m [x;x] w) r }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iApply (wp_repeat_call with "Hfn").
    iPoseProof (wp_pack m runtime receiver owned 2%nat api (i2v 2 ssize_t) [(p,x);(p,x)] _ w
      eq_refl eq_refl (covers_twice (p,x)) with "Hapi [Hp] Hw") as "Hcall".
    { by rewrite /borrowed_list /= right_id. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hp Hr]".
    iEval (rewrite /borrowed_list /= right_id) in "Hp".
    by iFrame.
  Qed.
End Clients.
