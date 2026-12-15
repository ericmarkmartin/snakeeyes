From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text BuildValue BuildFormat.
From SnakeEyes.Iris Require Import Contract Effects BuildValue.
From SnakeEyes.CAPI Require Import CString Reference ObjectCall BuildValue.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

(* Keep the actual bytes, so the returned format permission is just
   as precise when an S or a separator is present. *)
Section Spelling.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : build_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition spelled (s : text) (p : loc * Qp) how modes :=
    (⌜accepts how modes s⌝ ∗ cstring_fraction p.1 p.2 s)%I.

  Local Notation spec := (build_spec m runtime (live receiver) (live owned)).
  Local Notation missing := (null_spec m runtime).

  Section Restrict.
  Context {V : Type}.
  Variable source : V -> list loc -> iProp Σ.
  Lemma ordinary entry :
    (∀ s, spec (spelled s) source entry) -∗ spec format source entry.
  Proof.
    iIntros "#H !>" (p v how args loans w Hcover) "Hf Hv Hr Ht Hw".
    iPoseProof ("H" $! (pattern how args.*1) p v how args loans w
      with "[//] [Hf] Hv Hr Ht Hw") as "Hcall".
    { iFrame "Hf". iPureIntro. apply canonical. }
    iApply (run_effect_wand with "Hcall").
    by iIntros (out after _) "[[_ $] $]".
  Qed.

  Lemma ordinary_null entry :
    (∀ s, missing (spelled s) source NULL_loc entry) -∗ missing format source NULL_loc entry.
  Proof.
    iIntros "#H !>" (p v mode w saved) "Hf Hv Hw".
    iPoseProof ("H" $! (pattern Automatic [mode]) p v mode w saved with "[Hf] Hv Hw") as "Hcall".
    { iFrame "Hf". iPureIntro. apply canonical. }
    iApply (run_effect_wand with "Hcall"). by iIntros (out after _) "[[_ $] $]".
  Qed.

  End Restrict.

  Definition objects arity api :=
    (∀ s, spec (spelled s) (direct arity) (object_binding owned (build_call api)))%I.
  Definition null_object api :=
    (∀ s, missing (spelled s) (direct 1) NULL_loc (object_binding owned (build_call api)))%I.

  Variable project : VaList.projection Σ.
  Definition via_copy api :=
    (∀ s, spec (spelled s) (cursor project) (object_binding owned (vcall api)))%I.
  Definition null_copy api :=
    (∀ s, missing (spelled s) (cursor project) NULL_loc (object_binding owned (vcall api)))%I.

  Lemma recover arity api :
    objects arity api -∗ build_api m runtime receiver owned arity api.
  Proof. exact (ordinary (direct arity) (object_binding owned (build_call api))). Qed.
  Lemma recover_va api :
    via_copy api -∗ va_api m runtime receiver owned project api.
  Proof. exact (ordinary (cursor project) (object_binding owned (vcall api))). Qed.
  Lemma recover_null api :
    null_object api -∗ null_api m runtime owned api.
  Proof. exact (ordinary_null (direct 1) (object_binding owned (build_call api))). Qed.
  Lemma recover_null_va api :
    null_copy api -∗ va_null_api m runtime owned project api.
  Proof. exact (ordinary_null (cursor project) (object_binding owned (vcall api))). Qed.
End Spelling.
