From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC BufferStorage GCReference GCHeader
  UnicodeRecord UnicodeClass UnicodeUnit UnicodeExtent UnicodePartition.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.

  Definition new_payload p c n := byte_block (new_start p c) (payload_bytes c n).

  Lemma split_new_body p c n :
    has_layout_loc p void* -> 0 ≤ n ->
    byte_block p (record_bytes c n) ⊣⊢
      common_header_space p ∗ new_payload p c n ∗ blank_trailer p c n.
  Proof.
    intros Hp Hn. have Hsize := record_partition c n Hn.
    rewrite (split_block p (record_bytes c n) (new_extent c) ltac:(lia))
      (split_new_header _ _ Hp) new_extent_bytes -new_start_offset.
    rewrite (split_block (new_start p c) (record_bytes c n - new_extent c) (payload_bytes c n) ltac:(lia))
      (payload_length _ _ Hn).
    replace (record_bytes c n - new_extent c - payload_bytes c n)%nat
      with (ly_size (it_layout (unit_type (class_width c)))) by lia.
    have -> : new_start p c +ₗ (class_kind c * n) = new_end p c n
      by rewrite /new_end unit_offset.
    rewrite (aligned_block _ _ (new_end_aligned p c n Hp)) /new_payload /blank_trailer.
    iSplit.
    - iIntros "(($ & Hcache) & $ & $)". done.
    - iIntros "($ & $ & $ & $)".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition new_shell p c n :=
    (⌜has_layout_loc p void*⌝ ∗ token ObjectDomain p (record_bytes c n) ∗
      byte_block (p +ₗ 33) 7 ∗ new_payload p c n)%I.

  Definition raw_unicode p c n :=
    (∃ data, ⌜Z.of_nat (length data) = allocation_size c n⌝ ∗
      owned_block (aligned_ticket token) ObjectDomain p data)%I.

  (* CPython allocates these records directly through PyObject_Malloc.
     In particular there is no GC prefix before the reference count. *)
  Theorem split_raw_unicode p c n :
    0 ≤ n ->
    raw_unicode p c n ⊣⊢
      count_space p ∗ type_space p ∗ blank_record p c n ∗ new_shell p c n.
  Proof.
    intros Hn. iSplit.
    - iIntros "(%data & %Hlen & [%Hp Hticket] & Hdata)".
      have Hsize : length data = record_bytes c n.
      { apply Nat2Z.inj. by rewrite record_length. }
      iDestruct (heap_mapsto_loc_in_bounds with "Hdata") as "#Hbound".
      iEval (rewrite Hsize) in "Hticket Hbound".
      have Hsplit := record_partition c n Hn.
      iAssert (loc_in_bounds p (new_extent c)) as "#Hh".
      { iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iAssert (loc_in_bounds p 16) as "#Hbase".
      { iApply (loc_in_bounds_shorten with "Hh").
        have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
        destruct (class_ascii c); lia. }
      iAssert (byte_block p (record_bytes c n)) with "[Hdata]" as "Hbytes".
      { iExists data. by iFrame. }
      iDestruct (split_new_body _ _ _ Hp Hn with "Hbytes") as
        "((Hcount & Htype & Hflags & Hpad) & Hpayload & Htail)".
      rewrite /count_space /type_space /blank_record /new_shell. by iFrame "Hbase Hh ∗".
    - iIntros "([_ Hcount] & [_ Htype] & (_ & Hflags & Htail) &
        %Hp & Hticket & Hpad & Hpayload)".
      iAssert (byte_block p (record_bytes c n)) with
        "[Hcount Htype Hflags Hpad Hpayload Htail]" as "Hbytes".
      { rewrite (split_new_body _ _ _ Hp Hn). by iFrame. }
      iDestruct "Hbytes" as (data Hdata) "Hdata".
      iExists data. rewrite /owned_block /aligned_ticket Hdata (record_length _ _ Hn). by iFrame.
  Qed.
End Storage.
