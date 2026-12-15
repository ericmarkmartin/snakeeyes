From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects.
From SnakeEyes.CAPI Require Import Unary Binding.

Section Scalar.
  Context `{!refinedcG Σ} {W R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable it : int_type.
  Variable encode : R -> Z.
  Variable sentinel : Z.

  Definition scalar_binding {A} (call : A -> expr) : binding Σ A (api_result R E) :=
    caesium_binding call (λ v out, val_to_Z v it = Some (encode_result encode sentinel out).1).

  Definition scalar_post (action : api_result R E -> W -> Prop) v :=
    (∃ out after, ⌜action out after⌝ ∗
      let '(n,err) := encode_result encode sentinel out in
      ⌜val_to_Z v it = Some n⌝ ∗ runtime after err)%I.

  Lemma scalar_resources_equiv {A} (call : A -> expr) arg (action : effect W R E) w
      (resources : iProp Σ) :
    WP call arg {{ v, resources ∗ scalar_post (action w) v }} ⊣⊢
    run_effect runtime (scalar_binding call) arg action w (λ _ _, resources).
  Proof.
    iSplit; iIntros "H"; iApply (wp_wand with "H"); iIntros (v) "H".
    - iDestruct "H" as "[HR H]". iDestruct "H" as (out after Hstep) "H".
      iExists out. destruct out; iDestruct "H" as "[$ Hw]"; iExists after; by iFrame.
    - iDestruct "H" as (out Hz after Hstep) "[$ Hw]". iExists out, after.
      destruct out; by iFrame.
  Qed.

  Lemma scalar_unary_equiv {O} (receiver : loc -> O -> iProp Σ)
      (action : O -> effect W R E) api :
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗ scalar_post (action x w) v }})%I ⊣⊢
    unary_spec runtime receiver action (scalar_binding (call_ptr api)).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x w) "Hp Hw";
      iPoseProof ("Hapi" with "Hp Hw") as "H";
      pose proof (scalar_resources_equiv (call_ptr api) p (action x) w (receiver p x)) as Heq.
    - by iEval (rewrite Heq) in "H".
    - by rewrite Heq.
  Qed.
End Scalar.

Section Output.
  Context `{!refinedcG Σ} {A R : Type}.
  Variable value_type flag_type : int_type.
  Variable results : R -> Z * Z.
  Variable call : A -> loc -> expr.

  (* The logical result may retain the full extracted integer even when
     the ABI only reports overflow. The binding owns a writable flag slot
     through the call and returns it initialized on every path. *)
  Definition scalar_output : binding Σ A R.
  Proof.
    refine {| run := λ arg Φ, (∀ slot, slot ↦|it_layout flag_type| -∗
      WP call arg slot {{ v, ∃ out flag,
        ⌜val_to_Z v value_type = Some (results out).1 ∧
          val_to_Z flag flag_type = Some (results out).2⌝ ∗
        slot ↦ flag ∗ Φ out }})%I |}.
    iIntros (arg Φ Ψ) "H Hk". iIntros (slot) "Hslot".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out flag) "(Hz & Hslot & H)". iExists out, flag.
    iFrame. by iApply "Hk".
  Defined.
End Output.
