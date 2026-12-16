From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Memory Unary Indexed.
From SnakeEyes.CPython Require Import SequenceCheck Probe ReferenceTrace MemoryGC GCReference
  UnicodeClass UnicodeRecord UnicodeExtent UnicodeNewFrame UnicodePayload UnicodeJoinText
  UnicodeModifiable UnicodeResizeGuard UnicodeResizePrefix UnicodeMoveFrame UnicodeMoveGuard
  UnicodeMove UnicodeCacheEmpty UnicodeMoveFields UnicodeMoveProbe UnicodeMoveMemory UnicodeMovePack.

Local Open Scope Z_scope.

Section Private.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition um_services e helper links c :=
    (um_reference e helper ∗ um_store_entries e links c ∗ um_cache_entries e ∗
      realloc_api (aligned_ticket token) ObjectDomain (um_realloc e))%I.

  Definition um_outcome e p new c s n Φ :=
    ((tracer_disabled (um_runtime e) -∗ uj_plain token new p c s -∗
        um_nomemory e (Φ (val_of_loc NULL_loc))) ∧
     (∀ r, ⌜r ≠ NULL_loc⌝ -∗ tracer_disabled (um_runtime e) -∗
        ur_prefix token new r c n (take n s) -∗ Φ (val_of_loc r)))%I.

  Lemma um_private_move e helper links p new c s n Φ :
    um_services e helper links c -∗ tracer_disabled (um_runtime e) -∗
    uj_plain token new p c s -∗ um_outcome e p new c s n Φ -∗
    um_mutate e p (Z.of_nat n) Φ.
  Proof.
    iIntros "(Hinit & #Hstore & #Hcache & Halloc) Htrace (%Ht & Hticket & Hrecord & Hdata) Hnext".
    iPoseProof "Hstore" as "[#Hkind _]".
    iPoseProof "Hcache" as "[[_ [#Hascii _]] _]".
    iExists c, (initialized_record p c (character_count s)). iFrame "Hrecord".
    iSplitR; first by iApply (um_observe_record with "Hkind Hascii").
    iIntros "Hrecord". rewrite /um_attempt. case_bool_decide as Hlarge.
    - iDestruct "Hnext" as "[Hfail _]".
      by iApply ("Hfail" with "Htrace [$Hticket $Hrecord $Hdata]").
    - iApply (um_purge_empty with "Hcache Hrecord"). iIntros "Hrecord".
      iExists None. iFrame "Htrace". iIntros "Htrace".
      iApply (um_request_from_memory with "Halloc Hinit Hstore Htrace [-Hnext] Hnext").
      by iApply (um_pack with "[$Hticket $Hrecord $Hdata]").
  Qed.

  (* Modifiability borrows the type pointer, signed hash and flags
     from a block that must still be transferable to the allocator. *)
  Lemma read_um_private m api p new c s flags :
    nu_type new = mo_base m ->
    modify_entries m api -∗
    reads_flag (uj_plain token new p c s ∗ type_flags (nu_type new) flags) (call_ptr api p) true.
  Proof.
    iIntros (Htype) "Hcode".
    iPoseProof (um_modify_word _ _ p c flags with "Hcode") as "#Hread".
    iApply (flag_access with "[] Hread").
    iIntros "!> [(%Ht & (Htype & Hlo & Hhi & Hticket) &
      (#Hb & (Hlen & Hhash & Hstate) & Htrailer) & Hdata) Hflags]".
    iAssert (loc_in_bounds p 40) as "#H40".
    { iApply (loc_in_bounds_shorten with "Hb").
      have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
      destruct (class_ascii c); lia. }
    rewrite -Htype. iSplitL "Hlo Hhi Hhash Hstate Htype Hflags"; first by iFrame "H40 ∗".
    iIntros "[(Hlo & Hhi & [_ Hhash] & Hstate & Htype) Hflags]".
    by iFrame "Hb ∗".
  Qed.

  Lemma wp_resize_compact_mutable api e p v n (P : iProp Σ) Φ :
    val_to_Z v i64 = Some n -> 0 < n ->
    fntbl_entry api (um_body e) -∗
    reads_flag P (call_ptr (ur_modifiable (um_resize e)) p) true -∗
    P -∗ (P -∗ um_mutate e p n Φ) -∗ WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "Hfn Hread HP Hnext".
    iApply (wp_resize_compact _ _ _ _ _ _ Hv Hn with "Hfn").
    iExists P, true. by iFrame.
  Qed.

  Theorem wp_resize_compact_private api e helper links m p new c s n flags v Φ :
    val_to_Z v i64 = Some (Z.of_nat n) -> 0 < Z.of_nat n -> nu_type new = mo_base m ->
    fntbl_entry api (um_body e) -∗ modify_entries m (ur_modifiable (um_resize e)) -∗
    um_services e helper links c -∗ tracer_disabled (um_runtime e) -∗
    uj_plain token new p c s -∗ type_flags (nu_type new) flags -∗
    (type_flags (nu_type new) flags -∗ um_outcome e p new c s n Φ) -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Htype) "Hfn Hcode Hservices Htrace Hobject Hflags Hnext".
    iApply (wp_resize_compact_mutable _ _ _ _ _
      (uj_plain token new p c s ∗ type_flags (nu_type new) flags)%I _ Hv Hn with
      "Hfn [Hcode] [$Hobject $Hflags]").
    { by iApply (read_um_private m _ _ _ _ _ _ Htype with "Hcode"). }
    iIntros "[Hobject Hflags]".
    by iApply (um_private_move with "Hservices Htrace Hobject (Hnext Hflags)").
  Qed.
End Private.
