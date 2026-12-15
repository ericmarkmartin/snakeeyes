From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodChange.
From SnakeEyes.Iris Require Import Contract Effects Methods MethodInvocation OperatorPhase
  LengthConversion ItemCalls.

Section Discard.
  Context {Σ : gFunctors} {W Id E X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable receiver : X -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.
  Local Notation refs := (success_refs hold).

  Definition discard_call_binding (drop : binding Σ Id unit) : binding Σ Id (api_result unit E).
  Proof.
    refine {| run := λ v Φ, run drop v (λ _, Φ (Returned tt)) |}.
    iIntros (v Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  Lemma implement_discard_call {K : Type} (key : K -> iProp Σ) action call drop :
    item_call_spec runtime receiver key hold action call -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime receiver key no_loan
      (λ x k, chain (action x k) (discard_result release))
      (chain_binding call (discard_call_binding drop)).
  Proof.
    iIntros "#Hcall #Hdrop !>" (x k w) "Hx Hk Hw".
    iApply (run_chain runtime call (discard_call_binding drop) (x,k) (action x k)
      (discard_result release) w (λ out _, receiver x ∗ key k ∗ refs out)%I
      with "(Hcall Hx Hk Hw) []").
    - iIntros (e mid _) "(Hx & Hk & _)". by iFrame.
    - iIntros (v mid _) "(Hx & Hk & Hv) Hw". iApply (run_wand drop with "(Hdrop Hv Hw)").
      iIntros (u) "H". iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.
End Discard.

Section Change.
  Context {Σ : gFunctors} {W Id E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable setting deleting : Id -> list Id -> effect W Id E.
  Variable release : Id -> option E -> W -> W -> Prop.
  Local Notation result := (api_result Id E).
  Local Notation method := (binding Σ (Id * list Id) result).
  Local Notation change := (change_call setting deleting).
  Local Notation update := (change_status setting deleting release).
  Local Notation writer := (writing hold).
  Local Notation pair := (Id * option Id)%type.

  Definition change_call_binding (set delete : method) : binding Σ (pair * Id) result.
  Proof.
    refine {| run := λ a, match a.1.2 with
      | Some v => run set (a.1.1,[a.2;v])
      | None => run delete (a.1.1,[a.2])
      end |}.
    intros [[x [v|]] k]; apply run_wand.
  Defined.

  Lemma implement_change_call set delete :
    invocation_spec runtime hold setting set -∗ invocation_spec runtime hold deleting delete -∗
    item_call_spec runtime writer hold hold (λ a, change a.2 a.1) (change_call_binding set delete).
  Proof.
    iIntros "#Hset #Hdelete !>" ([x [v|]] k w) "[Hx Hv] Hk Hw".
    - iPoseProof ("Hset" $! x [k;v] w with "Hx [Hk Hv] Hw") as "H"; first by iFrame.
      iApply (run_effect_wand with "H"). iIntros (out after _) "(Hx & [Hk [Hv _]] & Hr)".
      by iFrame.
    - iPoseProof ("Hdelete" $! x [k] w with "Hx [Hk] Hw") as "H"; first by iFrame.
      iApply (run_effect_wand with "H"). iIntros (out after _) "(Hx & [Hk _] & Hr)". by iFrame.
  Qed.

  Lemma implement_change_status set delete drop :
    invocation_spec runtime hold setting set -∗ invocation_spec runtime hold deleting delete -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime writer hold no_loan (λ a, update a.2 a.1)
      (chain_binding (change_call_binding set delete) (discard_call_binding drop)).
  Proof.
    iIntros "#Hset #Hdelete #Hdrop".
    iApply (implement_discard_call runtime hold writer release hold (λ a, change a.2 a.1)
      _ drop with "[] Hdrop"). by iApply (implement_change_call with "Hset Hdelete").
  Qed.

End Change.
