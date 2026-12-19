From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Objects Attributes.
From SnakeEyes.Iris Require Import Ownership Tracing.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import PresenceCode Immortal Decrement.
From SnakeEyes.Palladium Require Import Expression ExpressionOwnership ExpressionGraph
  GetterHeap PresenceGraph PresenceLookup PresenceProgram PresenceRoots.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceLast.

Module PresenceRootCount.
  Import Watched FieldTest WatchCall.
  Local Open Scope nat_scope.

  Definition held := test_roots CheckPresence.
  Definition ledger pinned := reserve ⊎ list_to_set_disj (held pinned).
  Definition count pinned := Z.of_nat (multiplicity 14 (ledger pinned ⊎ {[+ 14 +]})).
  Definition next pinned := Snapshot (stage_after pinned) [].

  (* Once the getter returns there is no class edge into 14. Its
     count in this profile is exactly the number of protected roots,
     including the returned temporary. *)
  Lemma count_exact pinned :
    count pinned = if pinned then 2%Z else 1%Z.
  Proof. destruct pinned; vm_compute; reflexivity. Qed.

  Section Client.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable pinned : bool.
    Variable physical : world -> iProp Σ.
    Local Notation obj := (ptr 14).
    Local Notation mid := (Snapshot Detached []).
    Local Notation frame :=
      (protected_frame γ heap (tracing_policy heap reserve retirement γ) (held pinned)).

    Definition remainder :=
      if pinned then full_count obj 1 1 else emp%I.

    (* Only a last release owes a deallocation callback. Its input
       includes the zero word. The callback returns in the world
       where the receiver's instance field has been overwritten. *)
    Definition cleanup dealloc :=
      if pinned then emp%I else
        (physical mid -∗ full_count obj 0 1 -∗
          WP call_ptr dealloc obj {{ _, physical (Snapshot Released []) }})%I.

    Lemma finish_release dealloc :
      cleanup dealloc -∗ physical mid -∗
      release_next dealloc obj (count pinned) 1 (physical (next pinned) ∗ remainder).
    Proof.
      rewrite count_exact /cleanup /remainder /next.
      destruct pinned.
      - iIntros "_ Hphysical Hword". by iFrame.
      - iIntros "Hfree Hphysical Hz".
        iApply (wp_wand with "(Hfree Hphysical Hz)"). by iIntros (_) "$".
    Qed.

    (* The optional read must expose the actual header of its result
       with the count computed from the caller's complete ledger.
       The traced graph changes at this API boundary. The bindings
       for the getter and the finalizer remain explicit premises. *)
    Theorem checked client api get xdec dec dealloc test :
      obj ≠ NULL_loc ->
      fntbl_entry client (impl_client_has_attr_checked api) -∗
      fntbl_entry api (impl_PyObject_HasAttrWithError get xdec) -∗
      PresenceLast.entries xdec dec dealloc test -∗
      (physical initial -∗ PresenceLast.hit get (ptr 2) (ptr 6)
        obj (count pinned) (physical mid)) -∗
      cleanup dealloc -∗ frame initial None -∗ physical initial -∗
      WP call_pair client (ptr 2) (ptr 6) {{ v,
        ⌜val_to_Z v i32 = Some 1%Z ∧
          field_at (heap (next pinned)) 2 read_key =
            Some (if pinned then 13 else 11)⌝ ∗
        frame (next pinned) None ∗ physical (next pinned) ∗ remainder }}.
    Proof.
      iIntros (Hnz) "Hclient Hapi Hentries Hget Hfree Hframe Hphysical".
      have Hcount : (0 < count pinned ≤ max_int i32)%Z.
      { rewrite count_exact. destruct pinned; done. }
      iApply wp_fupd.
      iPoseProof (finish_release dealloc with "Hfree") as "Hnext".
      iPoseProof (PresenceLast.client_hit Attribute client api get xdec dec dealloc test
        _ _ _ _ _ _ Hcount Hnz with "Hclient Hapi Hentries (Hget Hphysical) Hnext") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hphysical & Hcount)".
      rewrite !tracing_frame. iDestruct "Hframe" as "(Hs & _ & Hres & Hheld)".
      iMod (field_detach γ _ with "Hs") as "[Hs Hr]".
      iMod (field_discard γ _ pinned (test_alias _ _) with "Hs Hr") as "[Hs Hret]".
      iModIntro. iSplit.
      { iPureIntro. split; first done. rewrite field_value. by destruct pinned. }
      iSplitL "Hs Hret Hres Hheld".
      { iSplitL "Hs"; first done. iSplitL "Hret"; first done. by iFrame. }
      by iFrame.
    Qed.
  End Client.
End PresenceRootCount.
