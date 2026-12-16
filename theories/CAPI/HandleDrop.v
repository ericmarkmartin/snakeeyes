From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects RepeatCall.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles VectorArguments VectorRelease ReuseInput.
From SnakeEyes.CAPI Require Import Reference HandleTable.

Section Handle.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {W E : Type}.
  Variable γ : object_names.
  Variable tab : table Id.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ heap rest).
  Local Notation owned := (at_pointer tab (root γ)).

  (* A C truth test on a pointer also needs evidence that it lies in
     a live allocation. Keep that permission next to the reference. *)
  Definition testable x : iProp Σ := (root γ x ∗ wp_if_precond (address tab x))%I.

  Lemma testable_pointer : ⊢ owned_test (at_pointer tab testable) wp_if_precond.
  Proof.
    iIntros "!>" (p x) "[-> [Hx Htest]]". unfold at_pointer, testable, wp_if_precond.
    destruct (address tab x).1; iDestruct "Htest" as "#Htest"; iFrame "Hx #"; done.
  Qed.

  Definition location (obj : option Id) :=
    match obj with Some x => address tab x | None => NULL_loc end.

  (* A separate obligation on a foreign release body. The deferred
     collector profile removes one root and preserves the current
     world and exception. *)
  Definition drops (fn : loc) : iProp Σ :=
    (□ ∀ v obj Φ, ⌜val_to_loc v = Some (location obj)⌝ -∗
      run (graph_drop γ) obj Φ -∗ WP Call (Val fn) [Val v] {{ _, Φ tt }})%I.

  Theorem release_api fn (owns : loc -> Id -> iProp Σ) :
    (□ ∀ p x, owns p x -∗ owned p x) -∗ drops fn -∗
    decref_spec runtime owns no_change fn.
  Proof.
    iIntros "#Hown #Hdrop !>" (v obj w err) "Href Hw".
    iAssert (⌜val_to_loc v = Some (location obj)⌝ ∗ graph_reference γ obj obj)%I
      with "[Href]" as "[%Hv Hobj]".
    { rewrite reference_exact. destruct obj as [x|]; last by iFrame.
      iDestruct "Href" as (p [Hp _]) "Hx".
      iDestruct ("Hown" with "Hx") as "[-> Hx]". by iFrame. }
    iApply ("Hdrop" $! v obj
      (λ _, ∃ after, ⌜drop_effect no_change obj err w after⌝ ∗ runtime after err)%I with "[//]").
    iPoseProof (release_result γ heap rest) as "#Hrelease".
    by iApply ("Hrelease" with "Hobj Hw").
  Qed.

  Corollary release_testable fn :
    drops fn -∗ decref_spec runtime (at_pointer tab testable) no_change fn.
  Proof.
    iIntros "H". iApply (release_api with "[] H").
    iIntros "!>" (p x) "[$ [$ _]]".
  Qed.
End Handle.
