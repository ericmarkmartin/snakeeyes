From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text SequenceStorage BuilderProfile
  BuildValue BuildFormat ObjectBuild BuildNull.
From SnakeEyes.Iris Require Import Contract Effects Ownership BuildValue ObjectReserve
  BuildTags BuildNullable.
From SnakeEyes.CAPI Require Import Reference Binding ObjectCall CString BuildValue
  BuildFormat HandleTable CheckedHandle BuildWords ObjectBuild.
Require SnakeEyes.CAPI.VaList.

Section Bridge.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Variable tab : table Id.
  Local Notation profile := (model policy empty none system).
  Local Notation runtime := (ObjectReserve.state policy γ η ρ empty none system).
  Local Notation owns := (at_pointer tab (root γ)).
  Local Notation read := (checked_read tab).
  Local Notation give := (publish_pointer tab).
  Local Notation ordinary := (raw policy γ η ρ empty none read give).
  Local Notation all := (nullable policy γ η ρ empty none system NULL_loc read give).

  Section Input.
    Context {V : Type}.
    Variable source : V -> list loc -> iProp Σ.
    Variable call : (loc * Qp) * V -> expr.

    (* One and the same body supports ordinary pointers and the
       separate single-NULL case. The table check makes them disjoint. *)
    Lemma as_regular :
      reads_words source call all -∗ reads_words source call ordinary.
    Proof.
      iIntros "#Hfn !>" (p s v args Φ) "Hf Hv H".
      iApply ("Hfn" with "Hf Hv").
      iApply (regular_words policy γ η ρ empty none system NULL_loc read give with "[] H").
      iIntros (Ψ) "H". iDestruct (checked_nonnull with "H") as "[%Hnz _]". done.
    Qed.

    Theorem as_null :
      reads_words source call all -∗ ∀ s,
      null_spec profile runtime (spelled s) source NULL_loc (object_binding owns call).
    Proof.
      iIntros "#Hfn" (s).
      iPoseProof (implements_null policy γ η ρ empty none system NULL_loc read give
        pointer_value owns with "[]") as "#Hapi"; first iApply publish_spec.
      iIntros "!>" (p v mode w saved) "[%Hs Hf] Hv Hw".
      iPoseProof ("Hapi" $! s [NULL_loc] mode w saved with "[//] [//] Hw") as "H".
      iPoseProof (read_action source call all runtime owns p s v _ _ _ _
        with "Hfn Hf Hv H") as "H".
      iApply (run_effect_wand with "H"). iIntros (out after _) "(Hf & Hv & _)".
      by iFrame.
    Qed.
  End Input.

  Definition one fn := reads_words (direct 1%nat) (build_call fn) all.
  Definition copied (project : VaList.projection Σ) fn :=
    reads_words (cursor project) (vcall fn) all.

  Theorem both_direct fn :
    one fn -∗ objects profile runtime owns owns 1%nat fn ∗ null_object profile runtime owns fn.
  Proof.
    iIntros "#Hfn". iSplit; last by iApply (as_null with "Hfn").
    iApply direct_api. by iApply (as_regular with "Hfn").
  Qed.

  Theorem both_copied project fn :
    copied project fn -∗ via_copy profile runtime owns owns project fn ∗
      null_copy profile runtime owns project fn.
  Proof.
    iIntros "#Hfn". iSplit; last by iApply (as_null with "Hfn").
    iApply cursor_api. by iApply (as_regular with "Hfn").
  Qed.
End Bridge.
