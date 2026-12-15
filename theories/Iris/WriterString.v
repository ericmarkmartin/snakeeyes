From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods LengthConversion RootedCleanup
  Writer WriterPut.

(* A borrowed Unicode object may be used directly. For a temporary,
   the view comes with a way to recover the root for the final drop.
   The root is recovered after the write, even if the write failed. *)
Section String.
  Context {Σ : gFunctors} {W O P E R : Type}.
  Variable m : model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold access : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Local Notation status := (api_result unit E).
  Local Notation result := (api_result O E).
  Local Notation fragment := (api_result text E).
  Variable push : binding Σ (R * option O * text) status.
  Variable read : binding Σ O text.
  Variable drop : binding Σ O unit.
  Local Notation pushes := (push_spec (writer m) runtime access private damaged push).
  Local Notation valid := (step_spec runtime private damaged).

  Definition read_spec :=
    (□ ∀ x w, access x -∗ runtime w None -∗ run read x (λ s,
      ⌜string_view (strings m) w x s⌝ ∗ access x ∗ runtime w None))%I.
  Definition view x := (access x ∗ (access x -∗ hold x))%I.
  Definition make_spec (code : program Σ result) action (loan : iProp Σ) :=
    (□ ∀ w, loan -∗ runtime w None -∗ run_effect runtime code tt action w
      (λ out _, loan ∗ success_refs view out))%I.

  Definition borrow (transform : text -> text) x (r : R) :=
    Bind.invoke read x (λ s, emit push (Some x) (transform s) r).

  Theorem borrowed transform x :
    read_spec -∗ pushes -∗ valid (existing m transform x) (access x) (borrow transform x).
  Proof.
    iIntros "#Hread #Hpush !>" (r prefix w) "Hx Hr Hw".
    iApply (run_wand with "(Hread Hx Hw)"). iIntros (s) "(%Hview & Hx & Hw)".
    iPoseProof (put_rule (writer m) runtime access private damaged push (Some x) (transform s)
      with "Hpush") as "#H".
    iApply (run_wand with "(H Hx Hr Hw)"). iIntros (out) "Hdone".
    iDestruct "Hdone" as (final Hput) "[Hpost Hw]".
    iExists final. iFrame. iPureIntro. by exists s.
  Qed.

  Definition use transform r := dispatch (λ x, borrow transform x r).
  Definition render (code : program Σ result) transform (r : R) :=
    chain_binding code (cleanup_binding (use transform r) drop).

  Theorem temporary_rule code action loan transform :
    read_spec -∗ pushes -∗ drop_value_spec runtime hold (release m) drop -∗
    make_spec code action loan -∗
    valid (temporary m action transform) loan (render code transform).
  Proof.
    iIntros "#Hread #Hpush #Hdrop #Hmake !>" (r prefix w) "Hloan Hr Hw".
    iPoseProof (run_effect_frame with "Hr (Hmake Hloan Hw)") as "H".
    iApply (run_then_drop with "Hdrop H").
    - iIntros (e mid _) "[Hr [Hloan _]]". by iFrame.
    - iIntros (x mid _) "[Hr [Hloan [Hx Hrestore]]] Hw".
      iPoseProof (borrowed transform x with "Hread Hpush") as "#Hborrow".
      iApply (run_effect_wand with "(Hborrow Hx Hr Hw)").
      iIntros (out final _) "[Hx Hr]". iFrame. by iApply "Hrestore".
  Qed.
End String.
