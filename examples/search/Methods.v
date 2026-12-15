From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Calls Search Methods
  MethodContains ContainsOverride.
From SnakeEyes.CAPI Require Import Binary Search.
From SnakeEyes.Examples.Search Require Import Code Proof.

Section Known.
  Context `{!refinedcG Σ} {W O C E : Type}.
  Variable m : search_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation spec := (search_spec m runtime receiver).

  Lemma wp_known_count x key w answer after client test count p q :
    effect_at (count_if_present (max_int ssize_t) m x key) w answer after ->
    fntbl_entry client (impl_client_count_if_present test count) -∗
    spec Contains test -∗ spec Count count -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      ⌜val_to_Z v ssize_t = Some (encode_result id (-1) answer).1⌝ ∗
      runtime after (pending answer) }}.
  Proof.
    iIntros (Hknown) "Hfn Htest Hcount Hp Hq Hw".
    iPoseProof (wp_count_if_present m runtime receiver client test count p q x key w
      with "Hfn Htest Hcount Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv final Hout) "(Hp & Hq & Hw)".
    apply Hknown in Hout as [-> ->]. by iFrame.
  Qed.
End Known.

Section Methods.
  Context `{!refinedcG Σ} {W Slot C S E : Type} `{Countable Id}.
  Variable m : method_model W Id Slot E.
  Variable profile : membership_protocol W Id C S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation limit := (max_int ssize_t).
  Local Notation model := (membership_search limit m profile).
  Local Notation spec := (search_spec model runtime receiver).

  (* A failed descriptor lookup bypasses both iterator fallback and
     the second call in the generated client. *)
  Corollary wp_getter_error x key w d e after client test count p q :
    membership_slot profile w x = Some PythonContains ->
    find_special (method_attrs m) contains_name w x = Some d ->
    effect_at (prepare_target m d x) w (Raised e) after ->
    fntbl_entry client (impl_client_count_if_present test count) -∗
    spec Contains test -∗ spec Count count -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ runtime after (Some e) }}.
  Proof.
    intros Hslot Hlookup Hgetter.
    exact (wp_known_count model runtime receiver x key w (Raised e) after client test count p q
      (count_after_error _ _ _ _ _ _ _ _ Hslot
        (failed_member_getter limit m profile x key w d e after Hlookup Hgetter))).
  Qed.

  Corollary wp_false_member x key w after client test count p q :
    membership_slot profile w x = Some PythonContains ->
    effect_at (python_contains limit m profile x key) w (Returned false) after ->
    fntbl_entry client (impl_client_count_if_present test count) -∗
    spec Contains test -∗ spec Count count -∗
    receiver p x -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ receiver q key ∗
      ⌜val_to_Z v ssize_t = Some 0⌝ ∗ runtime after None }}.
  Proof.
    intros Hslot Hmiss.
    exact (wp_known_count model runtime receiver x key w (Returned 0) after client test count p q
      (count_after_miss _ _ _ _ _ _ _ Hslot Hmiss)).
  Qed.
End Methods.

Section Release.
  Context `{!refinedcG Σ}.
  Variable compare : comparison_model world nat failure.
  Variable runtime : world -> option failure -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation limit := (max_int ssize_t).
  Local Notation model := (membership_search limit methods (profile compare)).
  Local Notation spec := (search_spec model runtime receiver).

  (* An initially empty container acquires exactly one item when
     the answer is released. That item is the key itself. *)
  Corollary wp_late_count client test count p q :
    identical compare 6%nat 6%nat = true ->
    fntbl_entry client (impl_client_count_if_present test count) -∗
    spec Contains test -∗ spec Count count -∗
    receiver p 2%nat -∗ receiver q 6%nat -∗ runtime start None -∗
    WP call_pair client p q {{ v, receiver p 2%nat ∗ receiver q 6%nat ∗
      ⌜val_to_Z v ssize_t = Some 1⌝ ∗ runtime finished None }}.
  Proof.
    intros Hsame.
    exact (wp_known_count model runtime receiver 2%nat 6%nat start (Returned 1) finished
      client test count p q (count_changed compare limit ltac:(done) Hsame)).
  Qed.
End Release.
