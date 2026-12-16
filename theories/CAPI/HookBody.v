From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement Text Codecs Modules
  ImportCache RelativeNames ImportLevel ImportHooks HookBody HookRefinement.
From SnakeEyes.Iris Require Import Contract HookRefinement.
From SnakeEyes.CAPI Require Import Unary AsciiConversion ObjectCall ImportHooks.

Section Clients.
  Context `{!refinedcG Σ} {W A O P E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition object_entry (p : profile W O E) api :=
    unary_spec runtime receiver (import_name p) (object_binding owned (call_ptr api)).
  Definition byte_entry (p : profile W O E) decode api :=
    unary_spec runtime name (HookBody.import_bytes p decode)
      (object_binding owned (λ a,call_ptr api a.1)).

  Variable m : hooks W A O P E.
  Local Notation q := (project m).
  Local Notation utf8 := (decode_call
    (codec_ops (module_ops (registry (resolution (engine m))))) UTF8 None).

  Lemma projected_object api :
    import_api m runtime receiver owned api ⊣⊢ object_entry q api.
  Proof. reflexivity. Qed.

  Lemma projected_bytes api :
    bytes_api m runtime owned api ⊣⊢ byte_entry q utf8 api.
  Proof. reflexivity. Qed.

  Lemma refine_object p api :
    compatible p q ->
    object_entry p api -∗ import_api m runtime receiver owned api.
  Proof.
    intros Hfits. exact (specialize_object m p runtime receiver _ Hfits).
  Qed.

  Lemma refine_bytes p decode api :
    compatible p q -> (∀ raw,refines (decode raw) (utf8 raw)) ->
    byte_entry p decode api -∗ bytes_api m runtime owned api.
  Proof.
    intros Hfits Hd. exact (specialize_bytes m p runtime name _ _ Hfits Hd).
  Qed.
End Clients.
