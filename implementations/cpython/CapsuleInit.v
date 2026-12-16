From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells CapsuleCode CapsuleAccess
  CapsuleWrite.

Local Open Scope string_scope.

Definition capsule_stores (a b c m : loc) :=
  (((!{PtrOp} (Val m)) at{struct_capsule} "pointer") <-{PtrOp} (use{PtrOp} (Val a));
   ((!{PtrOp} (Val m)) at{struct_capsule} "name") <-{PtrOp} (use{PtrOp} (Val b));
   ((!{PtrOp} (Val m)) at{struct_capsule} "context") <-{PtrOp} (Val NULL_loc);
   ((!{PtrOp} (Val m)) at{struct_capsule} "destructor") <-{PtrOp} (use{PtrOp} (Val c));
   ((!{PtrOp} (Val m)) at{struct_capsule} "traverse_func") <-{PtrOp} (Val NULL_loc);
   ((!{PtrOp} (Val m)) at{struct_capsule} "clear_func") <-{PtrOp} (Val NULL_loc);
   Return (UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val m))))%E.

Section Initialize.
  Context `{!refinedcG Σ}.

  Definition capsule_blank p : iProp Σ :=
    (loc_in_bounds p (ly_size struct_capsule) ∗
      (p +ₗ 16) ↦|void*| ∗ (p +ₗ 24) ↦|void*| ∗ (p +ₗ 32) ↦|void*| ∗
      (p +ₗ 40) ↦|void*| ∗ (p +ₗ 48) ↦|void*| ∗ (p +ₗ 56) ↦|void*|)%I.

  Definition capsule_fields p payload name destructor : iProp Σ :=
    (cap_word OwnCapsule p "pointer" payload ∗ cap_word OwnCapsule p "name" name ∗
      cap_word OwnCapsule p "context" NULL_loc ∗
      cap_word OwnCapsule p "destructor" destructor ∗
      cap_word OwnCapsule p "traverse_func" NULL_loc ∗ cap_word OwnCapsule p "clear_func" NULL_loc)%I.

  Lemma wps_capsule_init a b c m p payload name destructor blocks Φ :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc c void* -> has_layout_loc m void* ->
    a ↦ val_of_loc payload -∗ b ↦ val_of_loc name -∗ c ↦ val_of_loc destructor -∗
    m ↦ val_of_loc p -∗ capsule_blank p -∗
    (a ↦|void*| -∗ b ↦|void*| -∗ c ↦|void*| -∗ m ↦|void*| -∗
      capsule_fields p payload name destructor -∗ Φ (val_of_loc p)) -∗
    WPs capsule_stores a b c m {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hb Hc Hm) "Ha Hb Hc Hm (#Hp & Hx & Hname & Hcell & Hcb & Htr & Hcl) Hnext".
    rewrite /capsule_stores.
    iApply (wps_capsule_arg m p "pointer" a payload _ _ _ ltac:(by eexists) Hm Ha
      with "Hp Hm Ha Hx"). iIntros "Hm Ha Hx".
    iApply (wps_capsule_arg m p "name" b name _ _ _ ltac:(by eexists) Hm Hb
      with "Hp Hm Hb Hname"). iIntros "Hm Hb Hname".
    iPoseProof (read_local_member m p struct_capsule "context" Hm ltac:(by eexists) with "Hp") as "#Hctx".
    iApply (wps_word with "Hctx Hm Hcell"). iIntros "Hm Hcell".
    iApply (wps_capsule_arg m p "destructor" c destructor _ _ _ ltac:(by eexists) Hm Hc
      with "Hp Hm Hc Hcb"). iIntros "Hm Hc Hcb".
    iPoseProof (read_local_member m p struct_capsule "traverse_func" Hm ltac:(by eexists)
      with "Hp") as "#Htraverse".
    iApply (wps_word with "Htraverse Hm Htr"). iIntros "Hm Htr".
    iPoseProof (read_local_member m p struct_capsule "clear_func" Hm ltac:(by eexists)
      with "Hp") as "#Hclear".
    iApply (wps_word with "Hclear Hm Hcl"). iIntros "Hm Hcl".
    wps_bind. iPoseProof (read_local m p Hm) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Hm"). iIntros "Hm". iApply wps_return.
    iApply ("Hnext" with "[Ha] [Hb] [Hc] [Hm] [-]").
    - by iApply (forget_pointer with "Ha").
    - by iApply (forget_pointer with "Hb").
    - by iApply (forget_pointer with "Hc").
    - by iApply (forget_pointer with "Hm").
    - rewrite /capsule_fields. iFrame "Hx Hname Hcb". by iFrame "Hp Hcell Htr Hcl".
  Qed.
End Initialize.
