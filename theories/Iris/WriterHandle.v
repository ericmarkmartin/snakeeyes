From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Realization Effects Bind Writer WriterPut WriterString.

(* A borrowed handle exposes its object for a single read and append.
   The caller gets back the original handle on either exit. *)
Section Handle.
  Context {Σ : gFunctors} {W O P E R H : Type}.
  Variable m : model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable access : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Variable push : binding Σ (R * option O * text) (api_result unit E).
  Variable read : binding Σ O text.
  Variable rep : H -> O -> iProp Σ.

  Definition resolve : binding Σ H O.
  Proof.
    refine {| run := λ h Φ, (∃ x, rep h x ∗ (rep h x -∗ Φ x))%I |}.
    iIntros (h Φ Ψ) "H Hk". iDestruct "H" as (x) "[Hx H]".
    iExists x. iFrame. iIntros "Hx". by iApply ("Hk" with "(H Hx)").
  Defined.

  Lemma realize_resolve : realizable resolve.
  Proof.
    iIntros (h Φ) "H". iDestruct "H" as (x) "[Hx H]".
    iModIntro. iExists x. by iApply "H".
  Qed.

  Definition focus :=
    (□ ∀ h x, rep h x -∗ access x ∗ (access x -∗ rep h x))%I.
  Definition handle transform h r :=
    invoke resolve h (λ x, borrow push read transform x r).

  Theorem borrowed_handle transform h x :
    focus -∗ read_spec m runtime access read -∗
    push_spec (writer m) runtime access private damaged push -∗
    step_spec runtime private damaged (existing m transform x) (rep h x) (handle transform h).
  Proof.
    iIntros "#Haccess #Hread #Hpush !>" (r prefix w) "Hh Hr Hw".
    iExists x. iFrame. iIntros "Hh". iDestruct ("Haccess" with "Hh") as "[Hx Hback]".
    iPoseProof (borrowed m runtime access private damaged push read transform x
      with "Hread Hpush") as "#H".
    iApply (run_effect_wand with "(H Hx Hr Hw)").
    iIntros (out mid _) "[Hx $]". by iApply "Hback".
  Qed.
End Handle.

(* A validation failure happens before any write to the prefix.
   No recovery of a damaged buffer is needed in this case. *)
Section Reject.
  Context {Σ : gFunctors} {W E R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Variable fail : W -> E -> W -> Prop.
  Variable report : program Σ (api_result text E).

  Definition report_spec :=
    (□ ∀ w, runtime w None -∗ run_effect runtime report tt (reject fail) w (λ _ _, emp))%I.

  Lemma rejected (loan : iProp Σ) :
    report_spec -∗ step_spec runtime private damaged (λ _, reject fail) loan (λ _, report).
  Proof.
    iIntros "#Hreport !>" (r prefix w) "Hloan Hr Hw".
    iApply (run_effect_wand with "(Hreport Hw)"). iIntros (out mid (e & -> & _)) "_".
    by iFrame.
  Qed.
End Reject.
