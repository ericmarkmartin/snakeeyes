From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ModuleDef.
From SnakeEyes.Iris Require Import Contract ModuleDef.
From SnakeEyes.CAPI Require Import Unary Ssize Binding.
Require SnakeEyes.CAPI.TypeSpec.

Definition immortal_count := (2 ^ 32 - 1)%Z.

(* Both C types designate the same storage. No increment accompanies
   the cast from PyModuleDef * to PyObject *. *)
Definition denotes (v : val) (d : loc) := pointer_value v (Some d).

Section Header.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable m : numbering W loc.
  Variable typ : loc.
  Variable runtime : W -> option E -> iProp Σ.

  Definition header (w : W) (d : loc) : iProp Σ :=
    (loc_in_bounds d 104 ∗
     (∃ t, ⌜d.2 ≠ 0 ∧ typ.2 ≠ 0 ∧ (t = typ ∨ (index m w d = 0 ∧ t = NULL_loc))⌝ ∗
        TypeSpec.integer_field d ssize_t immortal_count ∗
        TypeSpec.pointer_field (d +ₗ 8) t) ∗
     number (d +ₗ 24) (index m w d))%I.

  (* The m_init and m_copy fields, as well as the remaining declaration,
     may be framed across PyModuleDef_Init. *)
  Definition init_api api :=
    init_spec m (max_int ssize_t) runtime header denotes
      (projected_binding (call_ptr api) id).

  Lemma wp_repeat_calls api d w saved :
    can_init m (max_int ssize_t) d w ->
    init_api api -∗ header w d -∗ runtime w saved -∗
    WP call_ptr api d {{ _, WP call_ptr api d
      {{ post m (max_int ssize_t) runtime header denotes d w saved }} }}.
  Proof.
    apply (run_repeat m (max_int ssize_t) runtime header denotes
      (projected_binding (call_ptr api) id)).
  Qed.

  Definition indexed d w saved (v : val) : iProp Σ :=
    (⌜index_value v (assigned m d w) ∧ 0 < assigned m d w⌝ ∗
      ∃ after, ⌜initialize m (max_int ssize_t) d w after⌝ ∗
        header after d ∗ runtime after saved)%I.

  Lemma wp_index_call api d w saved :
    can_init m (max_int ssize_t) d w ->
    init_api api -∗ header w d -∗ runtime w saved -∗
    WP call_ptr api d {{ _, ∃ after,
      ⌜initialize m (max_int ssize_t) d w after ∧ 0 < index m after d ∧
        index m after d = assigned m d w⌝ ∗ header after d ∗ runtime after saved }}.
  Proof.
    apply (run_index m (max_int ssize_t) runtime header denotes
      (projected_binding (call_ptr api) id)).
  Qed.
End Header.
