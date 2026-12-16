From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Nullary Indexed PointerArray.
From SnakeEyes.CPython Require Import Fields ReserveFields IndexedFrame ArrayCopy
  TupleSlots TupleCollectCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record tuple_array := TupleArray {
  ta_track : loc; ta_newref : loc; ta_alloc : loc; ta_empty : loc
}.

Definition array_body a :=
  impl__PyTuple_FromArray (ta_track a) (ta_newref a) (ta_alloc a) (ta_empty a).
Definition tuple_start p := p at{struct_tupleobject}ₗ "ob_item".
Definition tuple_locals f t := [cf_i f; cf_obj f; t; cf_dst f].
Definition tuple_blocks a f t :=
  indexed_blocks (array_body a) "src" "n" (cf_src f) (cf_n f) (tuple_locals f t).

Lemma tuple_copy_code a f t :
  copy_code (tuple_blocks a f t) f (ta_newref a).
Proof. by repeat split. Qed.

Ltac tuple_jump :=
  iApply wps_goto; [rewrite /tuple_blocks /indexed_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Array.
  Context `{!refinedcG Σ}.

  Lemma wp_tuple_get_empty api rt :
    fntbl_entry api (impl_tuple_get_empty rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗
    WP Call (Val api) [] {{ r, ⌜r = val_of_loc (empty_tuple rt)⌝ }}.
  Proof.
    iIntros "Hapi #Hrt". iApply (wp_nullary with "Hapi"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_empty_tuple with "Hrt") as "#Htuple".
    iPoseProof (read_cast with "Htuple") as "#Hcast".
    iApply ("Hcast" with "[]"); first done. iIntros "_". by iApply wps_return.
  Qed.

  Definition tuple_post a f t Φ :=
    indexed_post (array_body a) (cf_src f) (cf_n f) (tuple_locals f t) Φ.

  Definition tuple_fill a src frac ys (p : loc) (Φ : val -> iProp Σ) :=
    (loc_in_bounds p (ly_size struct_tupleobject) ∗
     inline_space (tuple_start p) (length ys) ∗ pointer_array src frac ys ∗
     copy_refs (ta_newref a) ys
       (pointer_array src frac ys -∗ pointer_array (tuple_start p) 1 ys -∗
        WP call_ptr (ta_track a) p {{ _, Φ (val_of_loc p) }}))%I.

  Definition tuple_allocation a src frac ys (Φ : val -> iProp Σ) v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ Φ v) ∨
      (∃ p, ⌜v = val_of_loc p⌝ ∗ tuple_fill a src frac ys p Φ))%I.
End Array.
