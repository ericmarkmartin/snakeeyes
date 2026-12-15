From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Bind ObjectCall.

(* A single converter receives the actual context exactly once. A client
   supplies a proof of this call, including any resources the converter
   needs. Its postcondition may return different resources. Only the format
   and argument source are on loan across the callback. *)
Section Converter.
  Context {Σ : gFunctors} {F V K D A : Type}.
  Variable format : F -> iProp Σ.
  Variable source : V -> K -> D -> iProp Σ.
  Variable callback : K -> binding Σ D A.

  Definition spec (entry : binding Σ (F * V) A) :=
    (□ ∀ f v k d Φ, format f -∗ source v k d -∗ run (callback k) d Φ -∗
      run entry (f,v) (λ a, format f ∗ source v k d ∗ Φ a))%I.

  Definition read_spec (read : binding Σ (F * V) (K * D)) :=
    (□ ∀ f v k d, format f -∗ source v k d -∗
      run read (f,v) (λ p, ⌜p = (k,d)⌝ ∗ format f ∗ source v k d))%I.

  Definition implement (read : binding Σ (F * V) (K * D)) :=
    dispatch (λ args, invoke read args (λ p, invoke (callback p.1) p.2 finish)).

  Lemma from_read read : read_spec read -∗ spec (implement read).
  Proof.
    iIntros "#Hr !>" (f v k d Φ) "Hf Hv Hcb".
    iApply (run_wand with "(Hr Hf Hv)"). iIntros (p) "(-> & Hf & Hv)".
    iApply (run_wand with "Hcb"). iIntros (a) "Ha". by iFrame.
  Qed.
End Converter.

Section Owned.
  Context {Σ : gFunctors} {F V K D A W H O E : Type}.
  Variable format : F -> iProp Σ.
  Variable source : V -> K -> D -> iProp Σ.
  Variable callback : K -> binding Σ D A.
  Variable entry : binding Σ (F * V) A.
  Variable denotes : A -> option H -> Prop.
  Variable owned : H -> O -> iProp Σ.
  Local Notation lift := (owned_binding (E:=E) denotes owned).

  Lemma preserve_reference :
    spec format source callback entry -∗
    spec format source (λ k, lift (callback k)) (lift entry).
  Proof.
    iIntros "#Hapi !>" (f v k d Φ) "Hf Hv Hcb".
    iApply (run_wand entry with "(Hapi Hf Hv Hcb)"). iIntros (a) "(Hf & Hv & H)".
    iDestruct "H" as (out) "[Href H]". iExists out. by iFrame.
  Qed.

  Variable runtime : W -> option E -> iProp Σ.

  Theorem with_effect f v k d (action : effect W O E) w Q :
    spec format source callback entry -∗ format f -∗ source v k d -∗
    run_effect runtime (lift (callback k)) d action w Q -∗
    run_effect runtime (lift entry) (f,v) action w (λ out after,
      format f ∗ source v k d ∗ Q out after).
  Proof.
    iIntros "H Hf Hv Hcb".
    iPoseProof (preserve_reference with "H") as "#Hapi".
    iApply (run_wand (lift entry) with "(Hapi Hf Hv Hcb)").
    iIntros (out) "(Hf & Hv & Hout)".
    iDestruct "Hout" as (after Ha) "[HQ Hw]". iExists after. by iFrame.
  Qed.
End Owned.
