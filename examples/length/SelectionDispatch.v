From SnakeEyes.Runtime Require Import Result Length Truth.
From SnakeEyes.Palladium Require Import Language Select.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Reference.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth
  ReferenceCode ReferenceWrappers Increment Retain.
From SnakeEyes.Examples.Length Require Import PairedSelection.

Section Promotion.
  Context `{!refinedcG Σ}.

  Definition promote_code api :=
    (∃ helper inc, fntbl_entry api (impl_Py_NewRef helper) ∗
      fntbl_entry helper (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* The logical reference escapes after the physical increment.
     Use CPython's low-word saturation rule even for aliased inputs. *)
  Lemma wp_counted_choice api p k :
    0 < k -> promote_code api -∗ low_count p k -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc p⌝ ∗ low_count p (incremented k) }}.
  Proof.
    iIntros (Hk) "Hapi Hk". iDestruct "Hapi" as (helper inc) "(Hfn & Hhelper & Hinc)".
    iApply (wp_reference_export _ _ _ _ _ (val_to_of_loc p) with "Hfn").
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc p) with "Hhelper").
    iApply (wp_retain with "Hinc"). iExists k. iFrame "Hk". iSplit; first done.
    iIntros "$". done.
  Qed.

  Context {W Id Slot Method F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable lookup : W -> Id -> option Method * option Method.
  Variable bool_code : Method -> (bool + addr)%type.
  Variable len_code : Method -> addr.
  Variable test : Method -> runtime_action W Id bool.
  Variable count : Method -> runtime_action W Id (length_value (max_int ssize_t)).
  Variable runtime : W -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  Theorem wp_selection_dispatch env how client truth promote p q x y w :
    select_entry how client truth promote -∗
    truth_heap lookup bool_code len_code runtime receiver env -∗
    truth_handlers lookup bool_code len_code test count runtime receiver -∗
    fntbl_entry truth (truth_body env) -∗ fntbl_entry (type_api env) TruthCode.impl_Py_TYPE -∗
    promote_code promote -∗ argument_counts runtime receiver owned -∗
    live_argument receiver p (Some x) -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_pair client p q {{ paired_selection m lookup test count runtime receiver owned
      how p q x y w }}.
  Proof.
    iIntros "Hclient Hheap Hhandlers Htruth Htype Hpromote Hcounts Hp Hq Hw".
    iDestruct "Hpromote" as (helper inc) "(Hfn & Hhelper & Hinc)".
    iPoseProof (wp_truth_export lookup bool_code len_code test count runtime receiver
      env IsTrue truth truth with "Hheap Hhandlers Htruth Htype []") as "Htest"; first done.
    iPoseProof (wp_Py_NewRef runtime receiver owned _ _ _ with "Hfn Hhelper Hinc Hcounts")
      as "Hnew".
    by iApply (wp_paired_selection with "Hclient Htest Hnew Hp Hq Hw").
  Qed.
End Promotion.
