From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement Text Codecs Modules
  ImportCache RelativeNames ImportLevel ImportHooks HookBody HookRefinement StatusPrefix.
From SnakeEyes.Iris Require Import Contract LoanFrame ImportHooks StatusPrefix HookWarning.
From SnakeEyes.CAPI Require Import Unary AsciiConversion Reference ObjectCall Warnings ImportHooks.

Section Bodies.
  Context `{!refinedcG Σ} {W A O P E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation bind api := (object_binding owned (λ a : loc * Qp,call_ptr api a.1)).

  Definition warning_entry (p : profile W O E) warning decode api :=
    unary_spec runtime name (before warning (import_bytes p decode)) (bind api).

  Variable m : hooks W A O P E.
  Local Notation q := (project m).
  Local Notation utf8 := (decode_call
    (codec_ops (module_ops (registry (resolution (engine m))))) UTF8 None).

  Lemma projected_warning api :
    no_block_api m runtime owned api ⊣⊢ warning_entry q (deprecate m) utf8 api.
  Proof. reflexivity. Qed.

  Lemma refine_warning p warning decode api :
    compatible p q -> refines warning (deprecate m) ->
    (∀ raw,refines (decode raw) (utf8 raw)) ->
    warning_entry p warning decode api -∗ no_block_api m runtime owned api.
  Proof.
    intros Hfits Hw Hd.
    exact (specialize_notice m p runtime name warning decode _ Hfits Hw Hd).
  Qed.

  (* A semantic implementation from the two public calls. The binding
     short-circuits on the warning status and preserves both C strings. *)
  Variable cls : loc.
  Variable msg : loc * Qp.
  Local Notation live := (live_argument receiver).
  Local Notation constants := (HookWarning.constants m live input cls msg).
  Local Notation state := (reserved constants runtime).

  Theorem compose_calls warn import :
    valid m runtime -∗ warn_api (warning_ops m) runtime receiver warn -∗
    bytes_api m runtime owned import -∗
    no_block_spec m state name
      (StatusPrefix.entry (notice (warn_entry warn) cls msg (i2v 1 ssize_t)) (bind import)).
  Proof.
    exact (HookWarning.compose m runtime live input level (warn_entry warn)
      cls msg (i2v 1 ssize_t) name (bind import) eq_refl).
  Qed.
End Bodies.
