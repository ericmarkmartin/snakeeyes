From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text StoredText.
From SnakeEyes.CPython Require Import ASCIIMask BufferStorage SequenceCheck UnicodeClass UnicodeRecord UnicodeExtent
  UnicodeNewFrame UnicodeAllocator UnicodeMaximum UnicodeModifiable UnicodeWriteFrame UnicodeWrite
  UnicodeMutable UnicodePrivate UnicodeStored UnicodeEqual UnicodeEqualClients UnicodeMutableEqual
  UnicodeWriteEqual.
From SnakeEyes.Examples.WriteEqual Require Import Code Body.

Local Open Scope Z_scope.

Section Pair.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Keep the allocation ticket, padding and initialized terminator
     while the writer and the comparison share the same object. *)
  Definition private_ticket p c n :=
    (⌜has_layout_loc p void*⌝ ∗ canonical_zero (new_end p c n) (class_width c) ∗
      token ObjectDomain p (record_bytes c n) ∗ byte_block (p +ₗ 33) 7)%I.

  Lemma new_uncached e p c n flags :
    class_ascii c = false -> 0 ≤ n -> feature flags (1 ≪ 28) = true ->
    type_flags (nu_type e) flags -∗ new_owner token e p c n -∗
    private_ticket p c n ∗ private_cache p c None ∗
    mutable_text p (nu_type e) c flags (replicate (Z.to_nat n) None).
  Proof.
    iIntros (Hc Hn Hflags) "Hflags Howner".
    iAssert (loc_in_bounds p 56) as "#Hbound".
    { iDestruct "Howner" as "(_ & _ & _ & (#Hb & _) & _)".
      have Hsize : new_extent c = 56%nat by destruct c.
      by iEval (rewrite Hsize) in "Hb". }
    iDestruct (new_owner_private token e p c n flags Hn Hflags with "Hflags Howner")
      as "[Hshell $]".
    rewrite /private_shell /initialized_trailer Hc.
    iDestruct "Hshell" as "(Hlayout & [Hzero Hclear] & Htoken & Hpad)".
    iSplitR "Hclear"; first by iFrame. by iApply (private_uncached with "Hbound Hclear").
  Qed.

  (* Initialize the second unit with 'b', then fill the first in
     the generated client. The allocator need not zero the payload. *)
  Lemma wp_write_equal_pair client store equal writer m links e views data
      p cv q nv ch c flags β bs :
    class_ascii c = false -> val_to_Z cv u32 = Some ch -> ch ≤ class_limit c ->
    val_to_Z nv i64 = Some (character_count (byte_val <$> bs)) ->
    fntbl_entry client (impl_client_write_equal equal store) -∗
    write_entries writer m links store c -∗
    ue_models equal e -∗ private_entries e views data c -∗ ue_readers e -∗
    mutable_text p (mo_base m) c flags [None; None] -∗ private_cache p c None -∗
    q ↦{β} scan_bytes bs -∗
    WP unicode_write store p (i2v 1 i64) (i2v 98 u32) {{ r,
      ⌜val_to_Z r i32 = Some 0⌝ ∗
      WP write_equal client p (i2v 0 i64) cv q nv {{ v,
        ⌜val_to_Z v i32 = Some (stored_utf8 (class_storage c) None [ch;98] (byte_val <$> bs))⌝ ∗
        mutable_text p (mo_base m) c flags [Some ch; Some 98] ∗ private_cache p c None ∗
        q ↦{β} scan_bytes bs }} }}.
  Proof.
    iIntros (Hc Hch Hwidth Hn) "Hfn #Hwrite Hequal Hentries Hread Hrow Hcache Hbytes".
    iPoseProof (wp_write_mutable writer m links store p (i2v 1 i64) (i2v 98 u32)
      1 98 c flags [None; None] ltac:(done) ltac:(done) ltac:(done) ltac:(by destruct c)
      with "Hwrite Hrow") as "Hstore".
    iApply (wp_wand with "Hstore"). iIntros (v) "[$ Hrow]".
    have Hvalid : valid_text [ch;98].
    { have Hmax : class_limit c ≤ 1114111 by destruct c.
      have Hlo : 0 ≤ ch := proj1 (val_to_Z_in_range _ _ _ Hch).
      constructor; last by repeat constructor. rewrite /codepoint. lia. }
    by iApply (wp_write_equal_filled client store equal writer m links e views data
      p (i2v 0 i64) cv q nv 0 ch c flags [None;Some 98] [ch;98] None β bs
      with "Hfn Hwrite Hequal Hentries Hread Hrow Hcache Hbytes").
  Qed.
End Pair.
