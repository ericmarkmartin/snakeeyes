From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment CountWord GCHeader Immortal ReleaseCode Decrement
  ReferenceTrace ReferenceTrack ObjectDropType ObjectDrop ObjectRelease.
Require SnakeEyes.CPython.ObjectDropCode.

Section Last.
  Context `{!refinedcG Σ}.

  Definition last_dispatch api rt e :=
    (fntbl_entry api (impl_Py_DECREF (re_dealloc e) (re_mortal e)) ∗
      fntbl_entry (re_mortal e) impl__Py_IsImmortal ∗
      fntbl_entry (re_dealloc e) (ObjectDropCode.impl__Py_Dealloc rt (re_type e)) ∗
      fntbl_entry (re_type e) ObjectDropCode.impl_Py_TYPE)%I.

  (* Load the destructor before entering the optional tracer. The
     continuation can use all fields, including the count now at zero.
     Neither callback is required to give back the same allocation. *)
  Theorem wp_last_dispatch api rt e p t hook (Q : iProp Σ) :
    last_dispatch api rt e -∗ tracer_state rt hook -∗ destructor_slot t (re_slot e) -∗
    type_word p t -∗ low_count p 1 -∗ upper_half p -∗
    (tracer_state rt hook -∗ destructor_slot t (re_slot e) -∗ type_word p t -∗
      full_count p 0 1 -∗ tracer_visit hook p true (WP call_ptr (re_slot e) p {{ _, Q }})) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "(Hdec & Hguard & Hdrop & Hget) Htrace Hslot Htype Hlo Hhi Hnext".
    iPoseProof (last_word with "Hlo Hhi") as "Hone".
    iApply (wp_decrement_mortal with "Hdec Hguard Hone"); first done.
    rewrite /release_next /=. iIntros "Hzero".
    iApply (wp__Py_Dealloc with "Hdrop Hget Htype Hslot Htrace").
    iIntros "Htype Hslot Htrace". by iApply ("Hnext" with "Htrace Hslot Htype Hzero").
  Qed.
End Last.
