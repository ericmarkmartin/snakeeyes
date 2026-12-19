From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing
  ExtendedStages ExtendedProgram.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition
  RegisteredNullable ExtendedInputs ExtendedProgram.

Section Graph.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Local Notation caller γ := (resources (root γ)).
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation release := (Runtime.ExtendedVectorProgram.drop (storage c)).
  Local Notation store γ η := (CountedTransition.counted γ pool η).

  Definition kept x out t :=
    (∃ γ η, facts γ ∗ caller γ x ∗
      RegisteredNullable.returned γ pool η (occurrences x) out t)%I.

  Definition released x out t :=
    (∃ γ η, facts γ ∗ caller γ x ∗ store γ η
      (RegisteredNullable.close release out t) (occurrences x) (pending out))%I.

  Lemma retain x s out t :
    heap_closed pool -> rooted pool (occurrences x) ->
    supported c pool -> ExtendedProgram.run c x s = (out,t) ->
    ⊢ |==> kept x out t.
  Proof.
    iIntros (Hclosed Hlive Hsafe Hrun).
    iMod (ExtendedInputs.start pool s x Hclosed Hlive) as (γ η) "(Hfacts & Ha & Hw)".
    iMod (ExtendedProgram.execute c pool γ η (caller γ) x s (occurrences x)
      out t Hsafe Hrun with "Ha Hw") as "[Ha Hr]".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* The caller's copy is released after the function, names and
     defaults. Aliasing a temporary causes two distinct releases. *)
  Lemma close x out t : kept x out t ==∗ released x out t.
  Proof.
    iIntros "H". iDestruct "H" as (γ η) "(Hfacts & Ha & Hr)".
    iMod (RegisteredNullable.release_with γ pool η release _ _ _ with "Hr") as "Hw".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Graph.
