From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import GCNew GCLinks GCAllocRaw MemoryGC InitVar InitStorage
  GenericGCStorage TupleCollectCode TupleArrayFrame TupleSlots TupleLimit.

Local Open Scope Z_scope.

Lemma tuple_start_offset p : tuple_start p = p +ₗ 24.
Proof. done. Qed.

Lemma tuple_array_aligned p :
  has_layout_loc p void* -> has_layout_loc (tuple_start p) void*.
Proof.
  intros Hp. rewrite tuple_start_offset.
  have H8 := next_word_aligned p Hp.
  have H16 := next_word_aligned _ H8.
  have H24 := next_word_aligned _ H16. by rewrite !shift_loc_assoc in H24.
Qed.

Section Storage.
  Context `{!refinedcG Σ}.

  Lemma inline_from_bytes k p (data : val) :
    length data = (8 * k)%nat -> has_layout_loc p void* ->
    p ↦ data -∗ inline_space p k.
  Proof.
    revert p data. induction k as [|k IH]; iIntros (p data Hlen Hp) "Hdata"; first done.
    iDestruct (split_word _ data ltac:(lia) Hp with "Hdata") as "[Hfirst Hdata]".
    iSplitL "Hfirst"; first done.
    by iApply (IH (p +ₗ 8) (drop 8 data) ltac:(rewrite length_drop; lia) (next_word_aligned _ Hp) with "Hdata").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition tuple_ticket n p :=
    token ObjectDomain (gc_head p) (Z.to_nat (16 + tuple_bytes n)).

  Definition tuple_raw_body n p : iProp Σ :=
    (size_space p ∗ loc_in_bounds p (ly_size struct_tupleobject) ∗
     inline_space (tuple_start p) (Z.to_nat n) ∗ tuple_ticket n p)%I.

  (* This proof starts from one malloc block, including the GC prefix.
     For a nonempty tuple the first array word is also the tail of the
     nominal 32-byte C struct. Each byte of that overlap is owned once. *)
  Lemma open_tuple_memory m data n :
    0 < n -> Z.of_nat (length data) = 16 + tuple_bytes n ->
    owned_block (aligned_ticket token) ObjectDomain m data -∗
    prefix_space (gc_object m) ∗ raw_block (tuple_raw_body n) (gc_object m).
  Proof.
    iIntros (Hn Hlen) "Hblock".
    have Hpos : 0 ≤ tuple_bytes n by rewrite /tuple_bytes; lia.
    iDestruct (open_gc_body token m data (tuple_bytes n) ltac:(lia) Hpos with "Hblock")
      as "(Hprefix & Hblock & %Hbytes)".
    iFrame "Hprefix". set p := gc_object m. set body_data := drop 16 data in Hbytes.
    iAssert (⌜has_layout_loc p void*⌝)%I as %Hp.
    { by iDestruct "Hblock" as "[[$ _] _]". }
    iAssert (loc_in_bounds p (ly_size struct_tupleobject)) as "#Hb".
    { iDestruct "Hblock" as "[_ Hdata]".
      iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
      iApply (loc_in_bounds_shorten with "Hb"). change (32 ≤ length body_data)%nat.
      rewrite /tuple_bytes in Hbytes. lia. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hnz _].
    change (1 ≤ p.2) in Hnz. iSplit; first by iPureIntro; lia.
    have Hhead : (header_bytes (Some n) ≤ length body_data)%nat.
    { change (24 ≤ length body_data)%nat. rewrite /tuple_bytes in Hbytes. lia. }
    iDestruct (open_instance (gc_body_ticket token) p (Some n) body_data Hhead with "Hblock")
      as "((Htype & Hcount & Hsize) & Htoken & Hslots)".
    iFrame "Htype Hcount Hsize Hb".
    have Hslots : length (payload c_target (Some n) body_data) = (8 * Z.to_nat n)%nat.
    { change (length (drop 24 body_data) = 8 * Z.to_nat n)%nat.
      rewrite length_drop. rewrite /tuple_bytes in Hbytes. lia. }
    iSplitL "Hslots".
    - by iApply (inline_from_bytes _ _ _ Hslots (tuple_array_aligned _ Hp) with "Hslots").
    - rewrite /gc_body_ticket /tuple_ticket Hslots.
      replace (Z.to_nat (16 + tuple_bytes n)) with
        (16 + (header_bytes (Some n) + 8 * Z.to_nat n))%nat; first done.
      change (16 + (24 + 8 * Z.to_nat n) = Z.to_nat (16 + tuple_bytes n))%nat.
      rewrite /tuple_bytes. lia.
  Qed.
End Storage.
