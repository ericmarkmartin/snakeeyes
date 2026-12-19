From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Finalizers FinalizerRead.
From SnakeEyes.Iris Require Import Contract Realization Ownership StorageRead GC Finalizers.

(* A read borrows the authoritative graph and the finalizer table. It
   requires no mutable record permissions. Those can remain with the
   caller of a method which is currently executing. *)
Section Registry.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id bool}.
  Variable γ : object_names.
  Variable κ : gname.
  Implicit Types (w : finalizer_world Id) (x : Id).

  Definition stored w :=
    (object_store γ (graph w) (roots w) ∗ table κ (finalizers w))%I.
  Definition evidence w x (b : bool) : iProp Σ :=
    if b then Finalizers.finalized κ x else ⌜¬called w x⌝%I.

  Lemma available w x :
    stored w -∗ root γ x -∗ ⌜live (graph w) x⌝.
  Proof. iIntros "[Hs _] Hx". by iApply (root_live with "Hs Hx"). Qed.

  Lemma certify w x :
    stored w -∗ root γ x -∗ evidence w x (value IsFinalized w x).
  Proof.
    iIntros "Hs Hx". iDestruct (available with "Hs Hx") as %Hlive.
    have Hbit := marked_live w x Hlive. destruct (value IsFinalized w x).
    - iDestruct "Hs" as "(_ & _ & Hflags)".
      by iDestruct (big_sepM_lookup _ _ _ _ (proj1 Hbit eq_refl) with "Hflags") as "$".
    - iPureIntro. intros Hcalled. by apply (proj2 Hbit) in Hcalled.
  Qed.

  Lemma stable w x :
    stored w -∗ root γ x -∗ Finalizers.finalized κ x -∗
    ⌜value IsFinalized w x = true ∧ ¬armed w x⌝.
  Proof.
    iIntros "Hs Hx Hmark". iDestruct (available with "Hs Hx") as %Hlive.
    iDestruct "Hs" as "(_ & Hauth & _)".
    iDestruct (ghost_map_lookup with "Hauth Hmark") as %Hcalled.
    iPureIntro. split; [by apply (proj2 (marked_live _ _ Hlive))|by apply already_called].
  Qed.

  Definition certificate field w x : iProp Σ :=
    match field with
    | IsTracked => ⌜value IsTracked w x = true⌝%I
    | IsFinalized => evidence w x (value IsFinalized w x)
    end.

  Global Instance persistent_certificate field w x : Persistent (certificate field w x).
  Proof.
    destruct field; simpl; first apply _.
    rewrite /evidence. destruct (value IsFinalized w x); apply _.
  Qed.

  Lemma certify_read field w x :
    stored w -∗ root γ x -∗ certificate field w x.
  Proof.
    destruct field; last apply certify.
    iIntros "Hs Hx". iDestruct (available with "Hs Hx") as %Hlive.
    iPureIntro. by apply tracked_live.
  Qed.

  Definition observer field : binding Σ Id bool :=
    storage_read (λ w (_ : unit),stored w)
      (λ w x,(λ b,inspect field true (Some b)) <$> gc_header w x).

  Lemma realize_observer field : realizable (observer field).
  Proof. apply realize_storage_read. Qed.

  Lemma run_observer field w x :
    stored w -∗ root γ x -∗ run (observer field) x (λ b,
      ⌜b = value field w x⌝ ∗ stored w ∗ root γ x)%I.
  Proof.
    iIntros "Hs Hx". iDestruct (available with "Hs Hx") as %Hlive.
    iApply (run_storage_read _ _ w tt x (value field w x) with "Hs").
    { destruct Hlive as [d Hd]. by rewrite /value /gc_header Hd. }
    iIntros "$". by iFrame.
  Qed.

  Context {E : Type}.
  Variable extra : gc_state (finalizer_world Id) -> option E -> iProp Σ.
  Definition runtime s err := (stored (payload s) ∗ extra s err)%I.
  Definition receiver p x := (⌜p = x⌝ ∗ root γ x)%I.

  Theorem observer_ok field :
    ⊢ observation_spec runtime model receiver field (observer field).
  Proof.
    iIntros "!>" (p x s err) "[-> Hx] [Hs Hr]".
    iPoseProof (run_observer field (payload s) x with "Hs Hx") as "H".
    iApply (run_wand with "H").
    iIntros (b) "(-> & Hs & Hx)". iSplitL "Hx"; first by iFrame.
    iExists s. iFrame. iPureIntro. by apply exact_read.
  Qed.
End Registry.
