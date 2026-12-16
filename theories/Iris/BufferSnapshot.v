From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs BufferExports BufferAccess
  BufferSnapshot.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Consumption Argument
  LengthConversion StorageRead BufferScope Realization RealizeEffects.
Local Open Scope Z_scope.

Section Snapshot.
  Context {Σ : gFunctors} {W O B T E P A : Type}.
  Variable cm : codec_model W O E.
  Variable image : W -> issued T O B -> option text.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable use : O -> text -> effect W A E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable live : A -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation request := (P * issued T O B)%type.
  Local Notation data_root := (λ a : O * text, hold a.1)%I.
  Local Notation loan := (simple fields ticket).
  Local Notation result := (api_result A E).
  Local Notation copy := (input_call cm (CopyBytes Bytes)).
  Local Notation copied := (snapshot cm image).

  (* Reading the active view must justify the exact bytes in the
     current world. This entails no promise about later reads. *)
  Definition readable :=
    (□ ∀ p i w, loan (p,i) -∗ runtime w None -∗ ⌜∃ data, sampled image i w data⌝)%I.

  Variable make : binding Σ text (api_result O E).
  Variable drop : binding Σ O unit.
  Variable apply_to : binding Σ (O * text) result.

  Definition make_spec :=
    (□ ∀ data w, ⌜Forall (λ c, 0 <= c < 256) data⌝ -∗ runtime w None -∗
      run_effect runtime make data (copy data) w (λ out _, success_refs hold out))%I.

  Definition sample_entry : binding Σ request text :=
    storage_read runtime (λ w a, image w a.2).

  Definition copy_entry : binding Σ request (api_result (O * text) E).
  Proof.
    refine {| run := λ a Φ, run sample_entry a (λ data, run make data (λ out,
      Φ (match out with Returned tmp => Returned (tmp,data) | Raised e => Raised e end))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (data) "H".
    iApply (run_wand with "H"). iIntros (out) "H". by iApply "Hk".
  Defined.

  Lemma implement_copy :
    readable -∗ make_spec -∗
    loan_operation runtime loan data_root (λ a, copied a.2) copy_entry.
  Proof.
    iIntros "#Hread #Hmake !>" ([p i] w) "Hview Hw".
    iDestruct ("Hread" $! p i w with "Hview Hw") as %(data & Hdata).
    destruct Hdata as (He & Hlen & Hrange).
    iApply (run_storage_read runtime (λ w (a : request), image w a.2)
      w None (p,i) data _ He with "Hw").
    iIntros "Hw". iApply (run_wand make with "(Hmake [//] Hw)").
    iIntros ([tmp|e]) "H"; iDestruct "H" as (after Hmake) "[Hout Hw]".
    - iExists after. iFrame. iPureIntro. by exists data.
    - iExists after. iFrame. iPureIntro. by exists data.
  Qed.

  Definition use_spec := loan_operation runtime data_root live (λ a, use a.1 a.2) apply_to.
  Definition saved_entry := cleanup_binding apply_to (reindex_binding drop fst).
  Definition snapshot_entry := chain_binding copy_entry saved_entry.

  Lemma implement_saved :
    use_spec -∗ drop_value_spec runtime hold release drop -∗
    consuming runtime data_root live (saved release use) saved_entry.
  Proof.
    iIntros "#Huse #Hdrop". iApply (consume_release runtime data_root live
      (λ a, use a.1 a.2) apply_to (λ a, release a.1) (reindex_binding drop fst)
      with "Huse []").
    iIntros "!>" ([tmp data] w err) "Htmp Hw". by iApply ("Hdrop" with "Htmp Hw").
  Qed.

  Theorem implement_snapshot :
    readable -∗ make_spec -∗ use_spec -∗ drop_value_spec runtime hold release drop -∗
    worker_spec (through_snapshot cm image release use)
      runtime live fields ticket snapshot_entry.
  Proof.
    iIntros "#Hread #Hmake #Huse #Hdrop".
    iApply (chain_consumer runtime loan data_root live copy_entry saved_entry
      (λ a, copied a.2) (saved release use) with "[] []").
    - by iApply (implement_copy with "Hread Hmake").
    - by iApply (implement_saved with "Huse Hdrop").
  Qed.

  Lemma realize_snapshot :
    realizable make -> realizable apply_to -> realizable drop -> realizable snapshot_entry.
  Proof.
    intros Hmake Huse Hd. apply realize_chain.
    - iIntros (a Φ) "H".
      iMod (realize_storage_read runtime (λ w (a : request), image w a.2) a _
        with "H") as (data) "H".
      iMod (Hmake data _ with "H") as (out) "H". by iExists _.
    - apply realize_cleanup; first done. by apply realize_reindex.
  Qed.
End Snapshot.
