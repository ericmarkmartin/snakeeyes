From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Nullary.
From SnakeEyes.CPython Require Import IndexError UnicodeFromCode.

Local Open Scope string_scope.

Definition empty_unicode_expr (r : loc) :=
  (((((((Val r at{struct_runtime} "static_objects")
    at{struct_statics} "singletons") at{struct_singletons} "strings")
    at{struct_strings} "literals") at{struct_literals} "_py_empty")
    at{struct_empty} "_ascii") at{struct_literal_ascii} "ob_base")%E.

Definition empty_unicode (r : loc) :=
  ((((((r at{struct_runtime}ₗ "static_objects")
    at{struct_statics}ₗ "singletons") at{struct_singletons}ₗ "strings")
    at{struct_strings}ₗ "literals") at{struct_literals}ₗ "_py_empty")
    at{struct_empty}ₗ "_ascii") at{struct_literal_ascii}ₗ "ob_base".

Section Empty.
  Context `{!refinedcG Σ}.

  Lemma read_empty_unicode r :
    loc_in_bounds r (ly_size struct_runtime) -∗
    subobject (empty_unicode_expr r) (empty_unicode r) struct__object.
  Proof.
    iIntros "#Hr". rewrite /empty_unicode_expr /empty_unicode.
    do 7 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Lemma wp_unicode_get_empty api rt :
    fntbl_entry api (impl_unicode_get_empty rt) -∗ loc_in_bounds rt (ly_size struct_runtime) -∗
    WP Call (Val api) [] {{ v, ⌜v = val_of_loc (empty_unicode rt)⌝ }}.
  Proof.
    iIntros "Hapi Hrt". iApply (wp_nullary with "Hapi"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_empty_unicode with "Hrt") as "#Hempty".
    iApply "Hempty". iIntros "_". by iApply wps_return.
  Qed.
End Empty.
