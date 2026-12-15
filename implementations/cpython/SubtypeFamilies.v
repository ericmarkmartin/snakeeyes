From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import SizeDispatch TruthDispatch Probe TypeChecks SetSize
  TypeCode Subtype.

Section Families.
  Context `{!refinedcG Σ}.

  (* A receiver may need to compare with both set and frozenset. Borrow
     the same tp_mro and tuple fields for each comparison in turn. *)
  Definition subtype_access root t base sub (R : iProp Σ) : iProp Σ :=
    (□ (R -∗ subtype_fields root t base sub ∗ (subtype_fields root t base sub -∗ R)))%I.

  Lemma read_subtype_from_heap env api t base sub R :
    subtype_helpers env -∗ fntbl_entry api (impl_PyType_IsSubtype (mro_fn env)) -∗
    subtype_access (object_type_addr env) t base sub R -∗
    reads_flag R (call_pair api t base) sub.
  Proof.
    iIntros "#Hhelpers #Hfn #Hopen".
    iPoseProof (read_PyType_IsSubtype _ _ t base sub with "Hhelpers Hfn") as "#Hcheck".
    by iApply (flag_access with "Hopen Hcheck").
  Qed.

  (* Supplies the complex-family part of PyNumber_Check. An exact match
     needs no MRO or base-chain fields. *)
  Lemma family_from_heap env api t base sub R :
    subtype_helpers env -∗ fntbl_entry api (impl_PyType_IsSubtype (mro_fn env)) -∗
    valid_pointer R t -∗ valid_pointer R base -∗ R -∗
    (□ (⌜same_type t base = false⌝ -∗ subtype_access (object_type_addr env) t base sub R)) -∗
    family_view t base api (same_type t base || sub).
  Proof.
    iIntros "#Hhelpers #Hfn #Ht #Hbase HR #Hfields".
    iExists R, sub. iFrame "HR Ht Hbase". iSplit; first done.
    iIntros "!> %H". by iApply (read_subtype_from_heap with "Hhelpers Hfn (Hfields [])").
  Qed.

  (* Supplies the whole PyAnySet_Check obligation of PySet_Size, including
     both subtype branches and their short-circuit guards. *)
  Lemma set_family_from_heap env api p t set frozen s f R :
    (same_type t set || same_type t frozen || s || f) = true ->
    subtype_helpers env -∗ fntbl_entry api (impl_PyType_IsSubtype (mro_fn env)) -∗
    object_type p t -∗ valid_pointer R t -∗ valid_pointer R set -∗
    valid_pointer R frozen -∗ R -∗
    (□ (⌜(same_type t set || same_type t frozen) = false⌝ -∗
        subtype_access (object_type_addr env) t set s R)) -∗
    (□ (⌜(same_type t set || same_type t frozen || s) = false⌝ -∗
        subtype_access (object_type_addr env) t frozen f R)) -∗
    set_family p set frozen api.
  Proof.
    iIntros (Hmember) "#Hhelpers #Hfn Hobj #Ht #Hset #Hfrozen HR #Hs #Hf".
    iExists t, R, s, f. iFrame "Hobj HR Ht Hset Hfrozen". iSplit; first done.
    iSplit; iIntros "!> %H".
    - by iApply (read_subtype_from_heap with "Hhelpers Hfn (Hs [])").
    - by iApply (read_subtype_from_heap with "Hhelpers Hfn (Hf [])").
  Qed.
End Families.
