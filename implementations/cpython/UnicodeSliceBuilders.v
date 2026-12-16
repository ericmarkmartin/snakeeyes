From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeJoinText
  UnicodeSliceFrame UnicodeSliceSpan UnicodeSliceSource UnicodeSliceLoan
  UnicodeKindFrame UnicodeKindDispatch.

Local Open Scope Z_scope.

Definition uk_unit u c :=
  match c with
  | CompactASCII | CompactLatin => uk_one u
  | CompactBMP => uk_two u
  | CompactWide => uk_four u
  end.

Section Builders.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  (* Constructors receive a bounded read share of the slice's units.
     A four-byte loan can produce a string with narrower storage. *)
  Definition uk_api api c :=
    (□ ∀ d q s w, ⌜uj_fits c s⌝ -∗ ⌜ul_sized c s⌝ -∗ ⌜ul_aligned d c⌝ -∗
      d ↦{q} uj_units c s -∗ inner w None -∗
      uk_call api d (character_count s) (λ v, d ↦{q} uj_units c s ∗
        object_post inner owned (build model s w) v))%I.

  Definition uk_entries e u c :=
    if class_ascii c then uk_api (ul_from_ascii e) c
    else (fntbl_entry (ul_from_kind e) (uk_body u) ∗ uk_api (uk_unit u c) c)%I.

  Lemma uk_route_units u d c s Φ :
    uk_call (uk_unit u c) d (character_count s) Φ -∗
    uk_route u d (character_count s) (class_kind c) Φ.
  Proof.
    rewrite /uk_route bool_decide_eq_false_2; last by rewrite /character_count; lia.
    iIntros "Hcall". by destruct c.
  Qed.

  Lemma wp_ul_builder e u c :
    uk_entries e u c -∗ ul_builder model owned inner e c.
  Proof.
    rewrite /uk_entries /ul_builder. destruct (class_ascii c) eqn:Ha.
    - iIntros "#Hapi !>" (d q s w) "Hfits Hsize Halign Hspan Hw".
      rewrite /ul_consume Ha. by iApply ("Hapi" with "Hfits Hsize Halign Hspan Hw").
    - iIntros "[#Hfn #Hapi] !>" (d q s w) "Hfits Hsize Halign Hspan Hw".
      rewrite /ul_consume Ha. iIntros (k v Hk Hv).
      iApply (wp_PyUnicode_FromKindAndData _ _ _ _ _ _ _ _ Hk Hv with "Hfn").
      iApply uk_route_units. by iApply ("Hapi" with "Hfits Hsize Halign Hspan Hw").
  Qed.
End Builders.
