From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells SequenceCheck
  GCHeader GCType GCPreHeader GCNew GCAllocRaw GCLinks GCTrackFrame
  GCDeleteFrame GCDeleteBlock CapsuleCode CapsuleCheck CapsuleInit
  CapsuleStorage CapsuleObserve.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma capsule_base p flags :
  plain_gc_flags flags -> storage_base p flags = gc_head p ∧ managed_extent flags = 0%nat.
Proof.
  intros Hflags. rewrite /storage_base (plain_preheader _ Hflags) /managed_extent (proj1 (proj2 Hflags)).
  done.
Qed.

Section Block.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Two GC links, count, type, and six member pointers. *)
  Lemma capsule_memory m :
    word_array m 10 -∗
    prefix_space (gc_object m) ∗ raw_block capsule_blank (gc_object m).
  Proof.
    iIntros "Hwords". iDestruct (gc_word_memory m 6 with "Hwords")
      as "[$ ($ & $ & $ & #Hb & Hwords)]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hx Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hname Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hctx Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hfn Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Htr Hwords]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hcl _]".
    by iFrame "Hb Hx Hname Hctx Hfn Htr Hcl".
  Qed.

  Definition capsule_ticket p := token ObjectDomain (gc_head p) 80%nat.

  (* Keep the allocator token exactly as returned on success. For a
     fresh capsule, the two unused callback fields contain null words. *)
  Lemma capsule_tail flags p :
    plain_gc_flags flags ->
    loc_in_bounds (gc_head p) 0 -∗ capsule_ticket p -∗ cap_word OwnCapsule p "traverse_func" NULL_loc -∗
    cap_word OwnCapsule p "clear_func" NULL_loc -∗ capsule_storage token p flags.
  Proof.
    intros Hflags. destruct (capsule_base p _ Hflags) as [Hbase Hpre].
    iIntros "#Hhead Hticket [_ [_ Htr]] [_ [_ Hcl]]".
    iExists [], (val_of_loc NULL_loc ++ val_of_loc NULL_loc)%list.
    have Hlen : length (val_of_loc NULL_loc) = 8%nat := val_of_loc_n_length _ _.
    rewrite Hbase Hpre length_app Hlen heap_mapsto_nil heap_mapsto_app Hlen shift_loc_assoc.
    iFrame. by iFrame "Hhead".
  Qed.

  Lemma unarmed_capsule e p payload flags :
    plain_gc_flags flags ->
    alloc_alive_loc (cap_base e) -∗ loc_in_bounds (cap_base e) 0 -∗ loc_in_bounds payload 0 -∗
    type_word p (cap_base e) -∗ gc_fresh p -∗ capsule_ticket p -∗
    capsule_fields p payload NULL_loc NULL_loc -∗
    observation_data OwnCapsule e p payload NULL_loc ∗
    cap_word OwnCapsule p "destructor" NULL_loc ∗ capsule_storage token p flags ∗ gc_fresh p.
  Proof.
    iIntros (Hflags) "Hlive Hbase Hp Htype Hfresh Hticket (Hx & Hname & Hcell & Hcb & Htr & Hcl)".
    iAssert (loc_in_bounds (gc_head p) 0) as "#Hhead".
    { iDestruct "Hfresh" as "[[#Hbound _] _]".
      iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iDestruct (capsule_tail _ _ Hflags with "Hhead Hticket Htr Hcl") as "Hstorage".
    by iFrame.
  Qed.
End Block.
