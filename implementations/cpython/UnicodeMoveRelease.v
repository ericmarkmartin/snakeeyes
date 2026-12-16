From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ReserveCells ClearSlot BufferStorage Immortal CountWord
  ReleaseCode Decrement GCHeader GCReference ObjectDropType ObjectDrop ObjectRelease
  UnicodeRecord UnicodeExtent UnicodeNewFrame UnicodeJoinFrame UnicodeJoinText
  UnicodeAppendClear UnicodeAppendArguments UnicodeMovePack.
Require SnakeEyes.CPython.ObjectDropCode.

Local Open Scope Z_scope.

Section Release.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A zero-count, fully initialized compact object at the entry
     to its type's destructor. There is no surviving reference. *)
  Definition um_dead p t c s := um_counted token p t c s 0.

  Definition um_destructor r p t c s :=
    (free_slot t (re_free r) -∗ um_dead p t c s -∗
       WP call_ptr (re_slot r) p {{ _, free_slot t (re_free r) }})%I.

  Definition um_release dec rt r p t c s :=
    (fntbl_entry dec (impl_Py_DECREF (re_dealloc r) (re_mortal r)) ∗
      fntbl_entry (re_mortal r) impl__Py_IsImmortal ∗
      fntbl_entry (re_dealloc r) (ObjectDropCode.impl__Py_Dealloc rt (re_type r)) ∗
      fntbl_entry (re_type r) ObjectDropCode.impl_Py_TYPE ∗ um_destructor r p t c s)%I.

  (* The unsuccessful resize returned the original object at
     count one. Py_CLEAR publishes NULL before its last decref. *)
  Lemma um_cleanup e pv p rt r new c s (R : iProp Σ) :
    um_release (ua_dec e) rt r p (nu_type new) c s -∗
    pointer_word pv p -∗ uj_plain token new p c s -∗ release_fields rt r (nu_type new) -∗
    (pointer_word pv NULL_loc -∗ release_fields rt r (nu_type new) -∗ R) -∗
    ua_cleanup e pv (λ _, R).
  Proof.
    iIntros "(Hdec & Hguard & Hdrop & Hget & Hdestruct) Hslot
      (_ & (Htype & Hlo & Hhi & %Hp & Hticket & Hpad) & Hrecord & _ & Hdata)
      (Htrace & Hd & Hfree) Hnext".
    iExists p. iFrame "Hslot".
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Htype" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[z Hz].
    rewrite /ua_error /clear_slot bool_decide_false; last by intros ->.
    iFrame "Hb". iIntros "Hnull".
    iPoseProof (last_word with "Hlo Hhi") as "Hone".
    iApply (wp_decrement_mortal with "Hdec Hguard Hone"); first done.
    rewrite /release_next /=. iIntros "Hzero".
    iApply (wp__Py_Dealloc _ _ _ _ _ _ None with "Hdrop Hget Htype Hd Htrace").
    iIntros "Htype Hd Htrace".
    iApply (wp_wand with "(Hdestruct Hfree [$Hzero $Htype $Hticket $Hpad $Hrecord $Hdata])");
      first done.
    iIntros (v) "Hfree". by iApply ("Hnext" with "Hnull [$Htrace $Hd $Hfree]").
  Qed.
End Release.
