From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Presence PresenceCode ReleaseCode ReferenceWrappers
  Immortal Decrement.
From SnakeEyes.Examples.Lookup Require Import Proof.

Local Open Scope Z_scope.

(* One successful optional read, with an exact mortal reference count.
   This path uses the original signed immortality helper. There is no
   assumption that the discard can leave the runtime unchanged. *)
Module PresenceLast.
  Section Count.
    Context `{!refinedcG Σ}.

    Definition entries (xdec dec dealloc test : loc) :=
      (fntbl_entry xdec (ReleaseCode.impl_Py_XDECREF dec) ∗
       fntbl_entry dec (ReleaseCode.impl_Py_DECREF dealloc test) ∗
       fntbl_entry test impl__Py_IsImmortal)%I.

    Lemma wp_release xdec dec dealloc test value count (Q : iProp Σ) :
      0 < count ≤ max_int i32 ->
      value ≠ NULL_loc ->
      entries xdec dec dealloc test -∗ full_count value count 1 -∗
      release_next dealloc value count 1 Q -∗
      WP call_ptr xdec value {{ _, Q }}.
    Proof.
      iIntros (Hcount Hnz) "(Hx & Hd & Htest) Hword Hnext".
      iAssert (loc_in_bounds value 0) as "#Hbounds".
      { iDestruct "Hword" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc value) with "Hx []").
      { by iApply wp_if_precond_alloc. }
      rewrite decide_False; last done.
      by iApply (wp_decrement_mortal _ _ _ _ _ _ Hcount with "Hd Htest Hword Hnext").
    Qed.

    Definition hit (get p q value : loc) count (P : iProp Σ) :=
      (∀ slot : loc, slot ↦|void*| -∗
        WP Call (Val get) [Val p; Val q; Val slot] {{ v,
          ⌜val_to_Z v i32 = Some 1⌝ ∗ slot ↦ val_of_loc value ∗ full_count value count 1 ∗ P }})%I.

    (* The release continuation depends on the actual word returned
       alongside the temporary. At count one it must handle the
       deallocator. At count two it receives a word containing one. *)
    Theorem client_hit kind client api get xdec dec dealloc test p q value count
        (P Q : iProp Σ) :
      0 < count ≤ max_int i32 ->
      value ≠ NULL_loc ->
      fntbl_entry client (presence_client kind Propagate api) -∗
      fntbl_entry api (checked_body kind get xdec) -∗
      entries xdec dec dealloc test -∗ hit get p q value count P -∗
      (P -∗ release_next dealloc value count 1 Q) -∗
      WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗ Q }}.
    Proof.
      iIntros (Hcount Hnz) "Hclient Hapi Hentries Hhit Hnext".
      have Hfn : presence_client kind Propagate api = binary_forwarder api by destruct kind.
      rewrite Hfn. iApply (wp_forward_pair with "Hclient").
      iApply (wp_presence_path with "Hapi"). iIntros (slot) "Hslot".
      iApply (wp_wand with "(Hhit Hslot)"). iIntros (v) "(%Hv & Hs & Hword & Hmid)".
      iExists value,1. iFrame "Hs". iSplit; first done.
      iPoseProof (wp_release _ _ _ _ _ _ _ Hcount Hnz
        with "Hentries Hword (Hnext Hmid)") as "H".
      iApply (wp_wand with "H"). by iIntros (v') "$".
    Qed.
  End Count.
End PresenceLast.
