From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Immortal ReserveCells GCHeader
  GCDeleteFrame GCDeleteBlock CapsuleCode CapsuleCheck CapsuleObserve.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma capsule_layout p :
  p at{struct_capsule}ₗ "pointer" = p +ₗ 16 ∧
  p at{struct_capsule}ₗ "name" = p +ₗ 24 ∧
  p at{struct_capsule}ₗ "context" = p +ₗ 32 ∧
  p at{struct_capsule}ₗ "destructor" = p +ₗ 40 ∧
  ly_size struct_capsule = 64%nat.
Proof. done. Qed.

Section Storage.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Neither the observer nor capsule_dealloc touches traverse_func or
     clear_func. Carry their bytes and the exact allocation ticket. *)
  Definition capsule_storage p flags : iProp Σ :=
    (∃ prefix tail : val,
      ⌜length prefix = managed_extent flags ∧ length tail = 16%nat⌝ ∗
      storage_base p flags ↦ prefix ∗ (p +ₗ 48) ↦ tail ∗
      token ObjectDomain (storage_base p flags) (managed_extent flags + 80)%nat)%I.

  Lemma capsule_teardown e p x cell callback flags :
    observation_data OwnCapsule e p x cell -∗
    cap_word OwnCapsule p "destructor" callback -∗
    full_count p 0 1 -∗ capsule_storage p flags -∗
    delete_type p (cap_base e) ∗ alloc_alive_loc (cap_base e) ∗ teardown token p flags.
  Proof.
    iIntros "(((Htype & Halive & _) & Hptr & _) & Hctx & Hname) Hfn Hcount Hstorage".
    iDestruct "Hptr" as "[_ [_ Hptr]]". iDestruct "Hname" as "[_ [_ Hname]]".
    iDestruct "Hctx" as "[_ [_ Hctx]]". iDestruct "Hfn" as "[_ [_ Hfn]]".
    iDestruct "Hcount" as "(_ & _ & Hcount)".
    iDestruct "Hcount" as (count Hcount) "Hv".
    iDestruct "Hstorage" as (prefix tail [Hprefix Htail]) "(Hpre & Htail & Htoken)".
    iFrame "Htype Halive".
    iExists prefix, count, (val_of_loc x ++ val_of_loc NULL_loc ++
      val_of_loc cell ++ val_of_loc callback ++ tail)%list.
    iSplit; first by iPureIntro; split; last exact (val_to_Z_length _ _ _ Hcount).
    have Hfull : full_word p = p by rewrite /full_word /GetMemberLoc /= shift_loc_0.
    iEval (rewrite Hfull) in "Hv". iFrame "Hpre Hv".
    have Hlen : ∀ a, length (val_of_loc a) = 8%nat := λ _, val_of_loc_n_length _ _.
    rewrite !heap_mapsto_app !length_app !Hlen Htail !shift_loc_assoc.
    replace (managed_extent flags + 32 + (8 + (8 + (8 + (8 + 16)))))%nat
      with (managed_extent flags + 80)%nat by lia. by iFrame.
  Qed.
End Storage.
