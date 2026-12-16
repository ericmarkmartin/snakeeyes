From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ImportLevel ImportBytes.
From SnakeEyes.Iris Require Import Contract ImportBytes.
From SnakeEyes.CAPI Require Import AsciiConversion Reference ObjectCall ImportLevel
  DirectImport Precondition.

Section Bytes.
  Context `{!refinedcG Σ}.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation request := (λ input,import_bytes m input None None None 0).
  Local Notation take := (loc * Qp)%type.
  Local Notation invoke api := (λ a : take,direct_call api a.1).

  Definition bytes_entry api :=
    direct_bytes_spec m runtime name (object_binding owned (invoke api)).

  Lemma bytes_equiv api :
    bytes_entry api ⊣⊢
    (□ ∀ p input w, ⌜direct_input m input w⌝ -∗ name p input -∗ runtime w None -∗
      WP direct_call api p.1 {{ v,name p input ∗ object_post runtime owned
        (request input w) v }})%I.
  Proof.
    exact (object_when_equiv runtime name owned (invoke api) (direct_input m) request).
  Qed.

  Lemma restrict_general_bytes api :
    bytes_api m runtime receiver owned api -∗ bytes_entry api.
  Proof.
    iIntros "#H".
    iApply (restrict_general m runtime name (live_argument receiver)
      (λ v n,val_to_Z v i32 = Some n)
      (object_binding owned (import_call fst api)) NULL_loc (i2v 0 i32) eq_refl with "H []").
    done.
  Qed.
End Bytes.
