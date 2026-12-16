From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import BufferFillFrame ByteArrayHeap ByteArrayRuntime
  ByteArrayAcquire ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease
  ByteArrayConcatGet ByteArrayConcatExport ByteArrayConcatBuffer.

Local Open Scope Z_scope.

Section Pair.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Local Notation fmt := (fill_fmt (ag_fill f)).
  Local Notation receiver := (array_receiver d γ ptr).
  Local Notation exported := (ac_export d γ κ ptr).
  Implicit Types (P Q C yes no : iProp Σ).

  (* The same reference can serve two consecutive calls. In particular,
     a self-concatenation needs only one root across both releases. *)
  Definition ac_ordered P Q C := (P ∗ (P -∗ Q ∗ (Q -∗ C)))%I.

  Definition ac_holders h k x y C :=
    ac_ordered (receiver h x) (receiver k y) (ac_ordered (root γ x) (root γ y) C).

  Definition ac_owner h x := (receiver h x ∗ root γ x)%I.

  Lemma ac_two_owners h k x y :
    ac_owner h x -∗ ac_owner k y -∗ ac_holders h k x y (ac_owner h x ∗ ac_owner k y).
  Proof.
    iIntros "[Hh Hx] [Hk Hy]". iFrame "Hh". iIntros "Hh".
    iFrame "Hk". iIntros "Hk". iFrame "Hx". iIntros "Hx".
    iFrame "Hy". iIntros "Hy". by iFrame.
  Qed.

  Lemma ac_one_owner h x :
    ac_owner h x -∗ ac_holders h h x x (ac_owner h x).
  Proof.
    iIntros "[Hh Hx]". iSplitL "Hh"; first done. iIntros "Hh".
    iSplitL "Hh"; first done. iIntros "Hh". iSplitL "Hx"; first done. iIntros "Hx".
    iSplitL "Hx"; first done. iIntros "Hx". by iFrame.
  Qed.

  (* The counted inputs and active export registry are independent of
     the pending indicator. The reserve owns that indicator throughout. *)
  Definition ac_state w :=
    array_runtime d γ κ ptr outside (λ _ (_ : option unit), emp%I) fmt w None.

  Lemma ac_issue_pair e s h k x y w C yes no :
    ac_buffer_code d f e -∗ ac_holders h k x y C -∗ ac_state w -∗
    ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗
    (⌜array_member d x = true⌝ -∗ ⌜array_member d y = true⌝ -∗
      ac_ordered (root γ x) (root γ y) C -∗ ac_state w -∗
      exported (ac_va s) x -∗ exported (ac_vb s) y -∗ yes) -∗
    ac_visits e s h k yes no.
  Proof.
    iIntros "#Hcode [Hh Hk] Hw Hleft Hright Hnext".
    iDestruct (known_array with "Hh Hw") as %(_ & Hx & _).
    iApply (ac_buffer_get with "Hcode Hh Hw Hleft"). iIntros "Hh Hw Hleft".
    iDestruct ("Hk" with "Hh") as "[Hk Hroots]".
    iDestruct (known_array with "Hk Hw") as %(_ & Hy & _).
    iApply (ac_buffer_get with "Hcode Hk Hw Hright"). iIntros "Hk Hw Hright".
    by iApply ("Hnext" with "[] [] (Hroots Hk) Hw Hleft Hright").
  Qed.

  Lemma ac_return_pair e s x y w C Q :
    array_member d x = true -> array_member d y = true ->
    0 ≤ array_length d x -> 0 ≤ array_length d y ->
    ac_buffer_code d f e -∗ ac_ordered (root γ x) (root γ y) C -∗
    ac_state w -∗ exported (ac_va s) x -∗ exported (ac_vb s) y -∗
    (C -∗ ac_state w -∗ Q) -∗ ac_done e s Q.
  Proof.
    iIntros (Hx Hy Hn Hm) "#Hcode [Hx Hy] Hw Hleft Hright Hnext".
    iApply (ac_buffer_close with "Hcode Hx Hleft Hw"); [done|done|].
    iIntros "Hx Hw". iDestruct ("Hy" with "Hx") as "[Hy HC]".
    iApply (ac_buffer_close with "Hcode Hy Hright Hw"); [done|done|].
    iIntros "Hy Hw". by iApply ("Hnext" with "(HC Hy) Hw").
  Qed.
End Pair.
