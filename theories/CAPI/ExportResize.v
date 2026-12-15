From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result StringMutation BufferExports BufferAccess
  ByteArrayExports ExportResize.
From SnakeEyes.Iris Require Import Contract Ownership BufferExports ByteArrayExports.
From SnakeEyes.CAPI Require Import Binding Indexed StringMutation Status.
Local Open Scope Z_scope.

(* The live ticket relates the logical target to the registered view.
   It remains available for PyBuffer_Release even when resizing raises. *)
Section Resize.
  Context {B W E T O : Type} `{Countable T, Countable O, !refinedcG Σ, !objectsG Σ O,
    !ghost_mapG Σ T (export_view O B), !ghost_mapG Σ O (B * cells)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Variable changes : mutation_model W O E.
  Variable project : W -> byte_state T O B.
  Hypothesis laws : reflects_arrays changes project.
  Variable rest : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.

  Local Notation runtime := (byte_runtime η κ project rest).
  Local Notation handle := (resize_arg owned building MutableBytes).
  Local Notation ticket := (export_ticket γ κ).
  Local Notation api := (resize_api changes runtime owned building MutableBytes).

  Lemma wp_guarded fn (i : issued T O B) p v old n w :
    size_value v n -> 0 <= n ->
    storage_view changes MutableBytes w (provider i) old ->
    api fn -∗ ticket (ticket_id i) (registration i) -∗
    handle p (provider i) old -∗ runtime w None -∗
    WP call_index fn p v {{ z,
      ticket (ticket_id i) (registration i) ∗ handle p (provider i) old ∗
      ∃ out after, ⌜guarded changes (provider i) old n w out after ∧
          fits_array (project after) (registration i) ∧
          export_length (registration i) = Z.of_nat (length old) ∧
          val_to_Z z i32 = Some (encode_result Status.status_code (-1) out).1⌝ ∗
        runtime after (pending_error out) }}.
  Proof.
    iIntros (Hv Hn Hs) "Hapi Hticket Hp Hw".
    iPoseProof (run_guarded_resize γ η κ changes project laws rest handle size_value
      (int_binding Status.status_code (λ a : loc * val, call_index fn a.1 a.2))
      (ticket_id i) (registration i) p v old n w Hv Hn Hs with "Hapi Hticket Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iDestruct "H" as (out Hz) "($ & $ & H)".
    iDestruct "H" as (after) "(Hw & %Hfit & %Hpair)".
    destruct Hpair as [Hsize Hstep].
    iExists out,after. by iFrame.
  Qed.
End Resize.
