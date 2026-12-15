From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Integral Methods
  MethodNumber UnaryOverride.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Number Reference.
From SnakeEyes.Examples.Number Require Import Code Proof.

Section Unary.
  Context `{!refinedcG Σ} {W Slot S E : Type} `{Countable Id}.
  Variable profile : unary_profile W Id Slot S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation ints := (integers profile).
  Local Notation spec := (number_spec runtime receiver owned (number_lookup profile)
    (unsupported profile) (number_handler profile)).

  Lemma wp_known_answer op x w answer after client api p :
    effect_at (number_call profile op x) w answer after ->
    fntbl_entry client (number_client op api) -∗ spec op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned answer after v }}.
  Proof.
    iIntros (Hknown) "Hfn Hapi Hp Hw".
    iPoseProof (wp_number_client _ _ _ _ _ _ op client api p x w
      with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out final Hout) "Hresult". by apply Hknown in Hout as [-> ->].
  Qed.

  Corollary wp_retained_integer op x w n client api p :
    numeric_slot profile op w x = Some IntegerNumber ->
    integer_payload ints w x = Some n -> exact_integer ints w x -> keep_input op n = true ->
    fntbl_entry client (number_client op api) -∗ spec op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ optional_ref owned (Some x) v ∗ runtime w None }}.
  Proof.
    intros Hslot Hn Hexact Hkeep.
    exact (wp_known_answer op x w (Returned x) w client api p
      (exact_retained profile op x w n Hslot Hn Hexact Hkeep)).
  Qed.

  Corollary wp_warning_failure x w e after client api p :
    numeric_slot profile Invert w x = Some BooleanInvert ->
    effect_at (warn_invert profile) w (Raised e) after ->
    fntbl_entry client (impl_client_invert api) -∗ spec Invert api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros Hslot Hwarn.
    exact (wp_known_answer Invert x w (Raised e) after client api p
      (warning_error profile x w e after Hslot Hwarn)).
  Qed.

  Corollary wp_failed_descriptor op x w d e after client api p :
    numeric_slot profile op w x = Some PythonNumber ->
    find_special (method_attrs (unary_methods profile)) (unary_name op) w x = Some d ->
    effect_at (prepare_target (unary_methods profile) d x) w (Raised e) after ->
    fntbl_entry client (number_client op api) -∗ spec op api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros Hslot Hlookup Hgetter.
    exact (wp_known_answer op x w (Raised e) after client api p
      (binding_error profile op x w d e after Hslot Hlookup Hgetter)).
  Qed.

  (* Exact integer unary plus keeps x. The only remaining arithmetic
     effect is the exact integer constructor for -n. *)
  Lemma wp_negate_exact release client pos neg drop p x w n :
    numeric_slot profile Positive w x = Some IntegerNumber ->
    numeric_slot profile Negative w x = Some IntegerNumber ->
    integer_payload ints w x = Some n -> exact_integer ints w x ->
    fntbl_entry client (impl_client_negate_positive neg pos drop) -∗
    spec Positive pos -∗ spec Negative neg -∗ decref_spec runtime owned release drop -∗
    object_loan receiver owned wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ object_post runtime owned
      (cleanup release x (construct ints MakeInt (-n)) w) v }}.
  Proof.
    iIntros (Hpos Hneg Hn Hexact) "Hfn Hpos Hneg Hdrop Hloan Hp Hw".
    iPoseProof (wp_negate_positive _ _ _ _ _ _ release client pos neg drop p x w
      with "Hfn Hpos Hneg Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hv". iExists out, after. iFrame.
    iPureIntro. by apply (integer_negate_positive profile release x w n out after Hpos Hneg Hn Hexact).
  Qed.
End Unary.

Section Replacement.
  Context `{!refinedcG Σ}.
  Variable numbers : integral_model unary_world nat unary_error.
  Variable runtime : unary_world -> option unary_error -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation profile := (finalizer numbers).
  Local Notation spec := (number_spec runtime receiver owned (number_lookup profile)
    (unsupported profile) (number_handler profile)).

  Lemma wp_finalizer_change m client pos neg drop p :
    fntbl_entry client (impl_client_negate_positive neg pos drop) -∗
    spec Positive pos -∗ spec Negative neg -∗ decref_spec runtime owned release drop -∗
    object_loan receiver owned wp_if_precond -∗ receiver p 4%nat -∗ runtime (start m) None -∗
    WP call_ptr client p {{ v,
      receiver p 4%nat ∗ new_ref_result runtime owned (answer m) (final m) v }}.
  Proof.
    iIntros "Hfn Hpos Hneg Hdrop Hloan Hp Hw".
    iPoseProof (wp_negate_positive _ _ _ _ _ _ release client pos neg drop p 4%nat (start m)
      with "Hfn Hpos Hneg Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hresult".
    by apply (unary_trace numbers m) in Hstep as [-> ->].
  Qed.
End Replacement.
