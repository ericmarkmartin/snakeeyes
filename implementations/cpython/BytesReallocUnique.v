From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCHeader InitVar
  ReferenceTrace BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory
  BytesReallocFrame BytesReallocChoose BytesReallocDispatch BytesReallocTrace
  BytesReallocCall BytesReallocInit BytesReallocPack BytesReallocMemory.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope Z_scope.

Section Unique.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_owned p t xs :=
    (bytes_ticket token p (length xs) ∗ written_header p t (Some (Z.of_nat (length xs))) ∗
      (p +ₗ 24) ↦|it_layout i64| ∗ (p +ₗ 32) ↦ xs ∗
      bytes_end p (length xs) ↦|it_layout u8|)%I.

  Lemma br_owned_block p t xs : br_owned p t xs -∗ br_block token p t xs.
  Proof.
    iIntros "(Hticket & (Htype & Hlo & Hhi & Hsize) & Hhash & Hdata & Hz)".
    by iApply (br_pack with "Hticket Htype Hlo Hhi Hsize Hhash Hdata Hz").
  Qed.

  Definition br_services canonical e api get_size :=
    (br_entries e api get_size ∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT ∗
      br_initializers e ∗ br_allocator token canonical e)%I.

  Definition br_destroyed canonical e p pv t xs n Φ :=
    (pv ↦|void*| ∗ br_block token p t xs ∗ br_choices token canonical e pv t xs n Φ)%I.

  (* With both lengths positive and unequal, the count test selects
     realloc. A registered destroy callback gets all object fields back.
     It must still authorize the actual allocation and the slot write
     when it returns. No old pointer is used on success after realloc. *)
  Theorem wp_br_unique_trace canonical e api get_size pv iv n p t flags xs hook Φ :
    val_to_Z iv i64 = Some (Z.of_nat n) -> bytes_flag flags = true ->
    (0 < n)%nat -> xs ≠ [] -> length xs ≠ n ->
    br_services canonical e api get_size -∗ bytes_bounds token n -∗
    pointer_word pv p -∗ br_owned p t xs -∗ type_flags t flags -∗
    tracer_state (bn_runtime (br_new e)) hook -∗
    (pointer_word pv p -∗ br_owned p t xs -∗ type_flags t flags -∗
      tracer_state (bn_runtime (br_new e)) hook -∗
      tracer_visit hook p true (br_destroyed canonical e p pv t xs n Φ)) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hxs Hne) "(Hentries & Hcount & Hinit & Hmem) Hbounds Hp
      (Hticket & (Htype & Hlo & Hhi & Hsize) & Hhash & Hdata & Hz) Hflags Hstate Hvisit".
    have Hpositive : 0 < Z.of_nat (length xs).
    { destruct xs; first done. simpl. lia. }
    iApply (wp_br_positive _ _ _ _ _ _ _ _ _ _ 1 _ Hi Htype ltac:(lia) Hpositive ltac:(lia)
      with "Hentries Hcount Hp Htype Hflags Hsize Hlo Hhi").
    iIntros (s) "Hs Hp Htype Hflags Hsize Hlo Hhi". rewrite /br_positive bool_decide_eq_false_2;
      last by intros Hneq; apply Hneq.
    iPoseProof ("Hvisit" with "Hp [$Hticket $Htype $Hlo $Hhi $Hsize $Hhash $Hdata $Hz] Hflags")
      as "Hvisit".
    iApply (wps_br_trace with "Hs Hstate Hvisit"). iIntros "Hs (Hp & Hblock & Hchoices)".
    iApply (wps_br_realloc with "Hs Hp").
    by iApply (br_request_from_memory with "Hmem Hinit Hbounds Hblock Hchoices").
  Qed.
End Unique.
