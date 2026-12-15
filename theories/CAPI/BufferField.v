From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Stack Ssize BufferLayout BufferAccess.
Local Open Scope string_scope.

Section Field.
  Context `{!refinedcG Σ} {O B T : Type}.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.

  Lemma wp_length_field (py_buffer : struct_layout) a p i (Φ : val -> iProp Σ) :
    ly_size py_buffer = 80%nat -> is_Some (index_of (sl_members py_buffer) "len") ->
    p at{py_buffer}ₗ "len" = (p +ₗ 16) ->
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    view_fields address start auxiliary p i -∗
    (∀ v, ⌜index_value v (export_length (registration i))⌝ -∗
       a ↦ val_of_loc p -∗ view_fields address start auxiliary p i -∗ Φ v) -∗
    WP (use{IntOp ssize_t} ((!{PtrOp} (Val a)) at{py_buffer} "len"))%E {{ Φ }}.
  Proof.
    iIntros (Hsize Hmember Hfield Ha) "Ha (#Hbounds & Hn & Hrest) Hk".
    iDestruct "Hn" as (v [Halign Hv]) "Hn".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iAssert (loc_in_bounds p (ly_size py_buffer))%I as "#Hsize"; first by rewrite Hsize.
    wp_bind. iApply (wp_get_member _ _ p py_buffer with "Hsize"); [apply val_to_of_loc|done|].
    iNext. rewrite Hfield.
    iApply (wp_int_local _ _ _ _ _ Halign Hv with "Hn"). iIntros "Hn".
    iApply ("Hk" with "[//] Ha"). iFrame "Hbounds Hrest". iExists v. by iFrame.
  Qed.

End Field.
