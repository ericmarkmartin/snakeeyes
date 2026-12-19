From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import OptionalAttrFrame OptionalAttrRoute OptionalAttrExit
  OptionalAttr OptionalAttrIndicator.

Local Open Scope Z_scope.

(* One-shot variants for callers with a precise postcondition on
   the particular dictionary walk. The hit path needs no indicator
   service, and neither path constrains the pointer's count. *)
Section Exact.
  Context `{!refinedcG Σ}.
  Variable e : attr_symbols.
  Variable api p q t : loc.
  Local Notation header := (attr_header p q t (oa_generic e)).

  Definition attr_expected (x : loc) status (Q : iProp Σ) :=
    (λ y v, ⌜y = x ∧ val_to_Z v i32 = Some status⌝ ∗ Q)%I.

  Lemma wp_optional_exact slot x status Q :
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗
    header -∗ slot ↦|void*| -∗
    (header -∗ attr_generic e p q (attr_expected x status Q)) -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ v,
      ⌜val_to_Z v i32 = Some status⌝ ∗ slot ↦ val_of_loc x ∗ Q }}.
  Proof.
    iIntros "Hfn Hchecks Hheader Hslot Hnext".
    iPoseProof (wp_PyObject_GetOptionalAttr_generic e api p q t slot _
      with "Hfn Hchecks Hheader Hslot Hnext") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (y) "[Hslot [%Heq HQ]]". destruct Heq as [-> Hv]. by iFrame.
  Qed.

  Theorem wp_optional_hit slot x (Q : iProp Σ) :
    x ≠ NULL_loc ->
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗
    header -∗ slot ↦|void*| -∗
    (header -∗ WP attr_dict e p q {{ v, ⌜v = val_of_loc x⌝ ∗ wp_if_precond x ∗ Q }}) -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ v,
      ⌜val_to_Z v i32 = Some 1⌝ ∗ slot ↦ val_of_loc x ∗ Q }}.
  Proof.
    iIntros (Hnz) "Hfn Hchecks Hheader Hslot Hnext".
    iApply (wp_optional_exact with "Hfn Hchecks Hheader Hslot").
    iIntros "Hheader".
    iApply (wp_wand with "(Hnext Hheader)"). iIntros (v) "(-> & Htest & HQ)".
    iExists x. iSplit; first done. iFrame "Htest".
    rewrite decide_False; last done. by iFrame.
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  Theorem wp_optional_null slot w err :
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗ attr_probe runtime e -∗
    header -∗ slot ↦|void*| -∗
    (header -∗ WP attr_dict e p q {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ runtime w err }}) -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ v,
      ⌜val_to_Z v i32 = Some (attr_null_code err)⌝ ∗
      slot ↦ val_of_loc NULL_loc ∗ runtime w err }}.
  Proof.
    iIntros "Hfn Hchecks #Hprobe Hheader Hslot Hnext".
    iApply (wp_optional_exact with "Hfn Hchecks Hheader Hslot").
    iIntros "Hheader".
    iApply (wp_wand with "(Hnext Hheader)"). iIntros (v) "[-> Hw]".
    iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
    rewrite decide_True; last done.
    iApply (wp_wand with "(Hprobe Hw)"). iIntros (v) "H".
    iDestruct "H" as (p' Hv) "[Htest [%Hcode Hw]]".
    iExists p'. iFrame. done.
  Qed.
End Exact.
