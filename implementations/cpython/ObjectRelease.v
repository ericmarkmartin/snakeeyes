From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import Increment Immortal CountWord GCHeader GCReference
  ReleaseCode Decrement ObjectDrop MemoryFrame MemoryTable MemoryApi.

Record release_env := ReleaseEnv {
  re_mortal : loc;
  re_dealloc : loc;
  re_type : loc;
  re_slot : loc;
  re_free : loc
}.

Section Release.
  Context `{!refinedcG Σ}.

  Definition release_entries api rt e :=
    (fntbl_entry api (impl_Py_DECREF (re_dealloc e) (re_mortal e)) ∗
      fntbl_entry (re_mortal e) impl__Py_IsImmortal ∗
      object_drop_entries (re_dealloc e) rt (re_type e) (re_slot e))%I.

  Definition release_fields rt e t :=
    (tracer_disabled rt ∗ object_slots t (re_slot e) (re_free e))%I.

  Lemma last_word p : low_count p 1 -∗ upper_half p -∗ full_count p 1 1.
  Proof.
    iIntros "Hlo Hhi". iDestruct (join_count with "Hlo Hhi") as (q Hq) "[Hcount _]".
    destruct Hq as [Hq| ->]; last done. discriminate.
  Qed.

  (* A count of one takes the signed helper's in-range branch.
     The zero store reaches the terminal callback with the same type.
     That callback has no obligation to return the object. *)
  Theorem wp_release_last api rt e p t (Q : iProp Σ) :
    release_entries api rt e -∗ release_fields rt e t -∗
    type_word p t -∗ low_count p 1 -∗ upper_half p -∗
    (full_count p 0 1 -∗ type_word p t -∗ WP call_ptr (re_free e) p {{ _, Q }}) -∗
    WP call_ptr api p {{ _, release_fields rt e t ∗ Q }}.
  Proof.
    iIntros "(Hdec & Hguard & Hdrop) [Htrace Hslots] Htype Hlo Hhi Hfree".
    iPoseProof (last_word with "Hlo Hhi") as "Hword".
    iApply (wp_decrement_mortal with "Hdec Hguard Hword"); first done.
    rewrite /release_next /=. iIntros "Hzero".
    iApply (wp_drop_object with "Hdrop Htrace Htype Hslots").
    iIntros "Htype Hslots Htrace".
    iApply (wp_wand with "(Hfree Hzero Htype)"). iIntros (r) "HQ". by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition release_services api rt e :=
    (release_entries api rt e ∗ free_api token ObjectDomain (re_free e))%I.

  Lemma dispatch_release api rt e N tbl :
    release_entries api rt e -∗
    fntbl_entry (re_free e) (memory_body rt ObjectDomain FreeOp) -∗
    fixed_allocator N rt ObjectDomain tbl -∗ free_callback token ObjectDomain tbl -∗
    release_services api rt e.
  Proof.
    iIntros "Hrelease Hapi Htable Hcallback". iFrame "Hrelease".
    by iApply (wp_free_api with "Hapi Htable Hcallback").
  Qed.

  Theorem wp_release_block api rt e p t :
    release_services api rt e -∗ release_fields rt e t -∗
    type_word p t -∗ low_count p 1 -∗ upper_half p -∗
    (full_count p 0 1 -∗ type_word p t -∗ ∃ data, owned_block token ObjectDomain p data) -∗
    WP call_ptr api p {{ _, release_fields rt e t }}.
  Proof.
    iIntros "[Hentries Hfree] Hfields Htype Hlo Hhi Hjoin".
    iPoseProof (wp_release_last _ _ _ _ _ emp%I
      with "Hentries Hfields Htype Hlo Hhi [Hjoin Hfree]") as "Hcall".
    { iIntros "Hzero Htype". iDestruct ("Hjoin" with "Hzero Htype") as (data) "Hblock".
      by iApply (wp_free_block with "Hfree Hblock"). }
    iApply (wp_wand with "Hcall"). iIntros (r) "[$ _]".
  Qed.
End Release.
