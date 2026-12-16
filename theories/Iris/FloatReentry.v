From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Floating FloatMethods
  FloatSceneGraph FloatGraph FloatDispatch FloatReentry.
From SnakeEyes.Iris Require Import Ownership GraphEdit ObjectCall Publication
  Realization FloatMethods NumberFloat FloatProtocol GraphScalar FloatIndex
  FloatGraph ReenterLoan.
Require SnakeEyes.Iris.Floating.

Section Nested.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation handles := (logical_handle hold).

  Local Notation core := (float_core (profile ordinary) current
    (services γ η (install_entry γ η))).
  Local Notation trigger := (λ x, Nat.eqb x source).

  (* The reentrant warning calls the same dispatcher on the updated
     graph. The inner implementation has the ordinary warning service.
     [nested_actual] shows that repeating the outer service
     at the call site gives exactly the same behavior. *)
  Definition notice := notify_entry (drop γ η) trigger (install_entry γ η) core.
  Definition model := services γ η notice.
  Definition public_object := float_api (profile reenter) current model.
  Definition public_scalar := double_api (profile reenter) current model.

  Lemma ordinary_services :
    ⊢ service_spec (profile ordinary) no_number current hold
      (services γ η (install_entry γ η)).
  Proof. iApply services_ok. iApply install_ok. Qed.

  Lemma notice_ok : ⊢ warning_spec (profile reenter) current hold notice.
  Proof.
    iPoseProof (implement_cores (profile ordinary) no_number current hold _
      (exact_ok ordinary) (warning_ok ordinary) with "[]") as "[Hcore _]".
    { iApply ordinary_services. }
    iApply (implement_reentry current hold release_value (drop γ η)
      (λ _, install) (as_number ordinary) trigger (install_entry γ η) core with "[] Hcore []").
    - iApply install_ok.
    - iApply drop_ok.
  Qed.

  Lemma notice_real : realizable notice.
  Proof.
    have Hi : realizable (install_entry γ η) by apply realize_scalar_answer.
    pose proof (complete_services γ η _ Hi) as Hinner.
    exact (realize_reentry (drop γ η) trigger (install_entry γ η) core Hi
      (proj1 (realize_cores (profile ordinary) current _ Hinner))
      (realize_edit γ heap η (λ x w err, (tt,emit w (Release x err),err))
        (@Some nat) (λ _, None))).
  Qed.

  Theorem public_specs :
    ⊢ float_spec (profile reenter) no_number current handles
        (owned_binding (@eq (option nat)) handles public_object) ∗
      double_spec (profile reenter) current handles public_scalar.
  Proof.
    iApply (implement_pair (profile reenter) no_number current hold model
      (exact_ok reenter) (warning_ok reenter)).
    iApply services_ok. iApply notice_ok.
  Qed.

  Theorem public_real : realizable public_object /\ realizable public_scalar.
  Proof.
    exact (realize_pair (profile reenter) current model (complete_services γ η _ notice_real)).
  Qed.

  Corollary generic_scalar :
    ⊢ Iris.Floating.extract_spec (arithmetic (profile reenter)) current handles
      FloatValue public_scalar.
  Proof.
    iDestruct public_specs as "[_ Hd]".
    by iApply (double_refines (profile reenter) current handles public_scalar
      (covered reenter) with "Hd").
  Qed.
End Nested.
