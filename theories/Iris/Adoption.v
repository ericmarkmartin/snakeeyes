From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Methods Publication Realization.

(* Import and export one reference across a binding. The stored witness
   is a value with ownership of the represented handle. No pointer
   equality or choice of object representation is built into the rule. *)
Section Handles.
  Context {Σ : gFunctors} {W O E V H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation reference := (result_reference (E:=E) denotes owns).

  Definition held (x : O) := (∃ v, optional_owned denotes owns (Some x) v)%I.

  (* Reading a handle is a logical view change. The evidence for the
     pending error comes from the runtime, not from the absent value. *)
  Definition adopt : binding Σ V result.
  Proof.
    refine {| run := λ v Φ, (∃ out w, reference out v ∗ runtime w (pending out) ∗
        (reference out v -∗ runtime w (pending out) -∗ Φ out))%I |}.
    iIntros (v Φ Ψ) "H Hk". iDestruct "H" as (out w) "(Hr & Hw & H)".
    iExists out,w. iFrame. iIntros "Hr Hw". by iApply ("Hk" with "(H Hr Hw)").
  Defined.

  Lemma realize_adopt : realizable adopt.
  Proof.
    iIntros (v Φ) "H". iDestruct "H" as (out w) "(Hr & Hw & H)".
    iModIntro. iExists out. by iApply ("H" with "Hr Hw").
  Qed.

  Theorem import_result v out w :
    reference out v -∗ runtime w (pending out) -∗
    run adopt v (λ seen, ⌜seen = out⌝ ∗ success_refs held seen ∗ runtime w (pending seen)).
  Proof.
    iIntros "Hr Hw". iExists out,w. iFrame. iIntros "Hr Hw".
    iSplit; first done. iFrame. destruct out as [x|e]; last done. by iExists v.
  Qed.

  Definition hand_out : binding Σ result V.
  Proof.
    refine {| run := λ out Φ, (∃ v, reference out v ∗ (reference out v -∗ Φ v))%I |}.
    iIntros (out Φ Ψ) "H Hk". iDestruct "H" as (v) "[Hr H]". iExists v.
    iFrame. iIntros "Hr". by iApply ("Hk" with "(H Hr)").
  Defined.

  Lemma realize_hand_out : realizable hand_out.
  Proof.
    iIntros (out Φ) "H". iDestruct "H" as (v) "[Hr H]".
    iModIntro. iExists v. by iApply ("H" with "Hr").
  Qed.

  Theorem export_result absent :
    denotes absent None -> ⊢ publication_spec runtime held denotes owns hand_out.
  Proof.
    intros Habsent. iIntros "!>" ([x|e] w) "Hx Hw".
    - iDestruct "Hx" as (v) "Hr". iExists v. iFrame. iIntros "Hr". by iFrame.
    - iExists absent. iSplit; first done. iIntros "Hr". by iFrame.
  Qed.
End Handles.
