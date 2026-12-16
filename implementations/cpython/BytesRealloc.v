From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell SequenceCheck GCReference
  InitVar ReallocResult BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory
  BytesReallocFrame BytesReallocInit BytesReallocUnpack BytesReallocMemory BytesReallocUnique.

Local Open Scope Z_scope.

Section Private.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_null canonical pv :=
    (∃ r, ⌜realloc_decode canonical r NULL_loc⌝ ∗ ⌜has_layout_loc pv void*⌝ ∗ pv ↦ r)%I.

  Lemma br_null_exact pv : br_null true pv -∗ pointer_word pv NULL_loc.
  Proof.
    iIntros "(%r & %Hr & %Ha & Hp)". destruct Hr as [_ Hcanon].
    rewrite (Hcanon eq_refl eq_refl). by iFrame.
  Qed.

  Lemma br_take_record d p xs :
    bytes_record token d p (length xs) -∗ (p +ₗ 32) ↦ xs -∗
    br_owned token p (bn_type d) xs.
  Proof.
    iIntros "(Ht & Hheader & Hhash & Hz) Hdata".
    iPoseProof (forget_integer with "Hhash") as "Hhash".
    rewrite /br_owned. iFrame. iSplit; first done. iPureIntro. by apply has_layout_loc_1.
  Qed.

  Definition br_output canonical e pv xs n (Err R : iProp Σ) (r : val) :=
    ((⌜r = i2v (-1) i32⌝ ∗ br_null canonical pv ∗ Err) ∨
     (⌜r = i2v 0 i32 ∧ Z.of_nat (bytes_extent n) ≤ max_int i64⌝ ∗
       ∃ q, pointer_word pv q ∗ bytes_record token (br_new e) q n ∗
       br_payload q (take n xs) n ∗ R))%I.

  Definition br_paths e (Err R : iProp Σ) :=
    ((tracer_disabled (bn_runtime (br_new e)) -∗
        WP Call (Val (bn_oom (br_new e))) [] {{ _, Err }}) ∧
     (tracer_disabled (bn_runtime (br_new e)) -∗ R))%I.

  (* The original address is absent from the postcondition. A moving
     allocator and an in-place one must supply the same preserved
     prefix, writable tail, fresh count, size, hash and final NUL. *)
  Theorem wp__PyBytes_Resize_unique canonical e api get_size pv iv n p flags xs (Err R : iProp Σ) :
    val_to_Z iv i64 = Some (Z.of_nat n) -> bytes_flag flags = true ->
    (0 < n)%nat -> xs ≠ [] -> length xs ≠ n ->
    br_services token canonical e api get_size -∗ bytes_bounds token n -∗
    pointer_word pv p -∗ br_owned token p (bn_type (br_new e)) xs -∗
    type_flags (bn_type (br_new e)) flags -∗ tracer_disabled (bn_runtime (br_new e)) -∗
    br_paths e Err R -∗
    WP call_index api pv iv {{ r, type_flags (bn_type (br_new e)) flags ∗
      br_output canonical e pv xs n Err R r }}.
  Proof.
    iIntros (Hi Htype Hn Hxs Hne) "Hservices Hbounds Hp Howned Hflags Htrace Hpaths".
    iApply (wp_br_unique_trace _ _ _ _ _ _ _ _ _ _ _ _ None _ Hi Htype Hn Hxs Hne
      with "Hservices Hbounds Hp Howned Hflags Htrace").
    iIntros "Hp Howned Hflags Htrace".
    iPoseProof (forget_word with "Hp") as "Hp".
    iPoseProof (br_owned_block with "Howned") as "Hblock".
    rewrite /br_destroyed /br_choices. iFrame "Hp Hblock". iSplit.
    - iDestruct "Hpaths" as "[Hoom _]". iIntros (r Hr Ha) "Hp". iApply (wp_wand with "(Hoom Htrace)"). iIntros (v) "Herr".
      iFrame "Hflags". iLeft. iSplit; first done. iFrame "Herr". iExists r. by iFrame.
    - iDestruct "Hpaths" as "[_ Hrestore]". iIntros (q Hlimit) "(Hticket & Htype & Hcount & Hfields & Hpayload)".
      iExists None. iFrame "Hcount Htrace".
      iIntros "Hp Hlo Hhi Htrace". iExists q. iFrame "Hp Hfields".
      iIntros "Hp (Hsize & Hhash & Hz)". iFrame "Hflags". iRight. iSplit; first done.
      iPoseProof ("Hrestore" with "Htrace") as "HR".
      iExists q. rewrite /bytes_record /written_header. by iFrame.
  Qed.
End Private.
