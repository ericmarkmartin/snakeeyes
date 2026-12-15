From Stdlib Require Import ZArith.
From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed TupleView GraphTuple.
From SnakeEyes.Iris Require Import Contract Ownership GraphRead GraphHandles GraphIndicator
  GraphRoots GraphTuple TupleProtocol.

Section Accounting.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable exc : Id.
  Local Notation slot := (error_slot γ η).
  Implicit Types (Φ : option Id -> iProp Σ).

  Lemma tuple_hit_roots h rs x xs n y Φ :
    read_tuple h x = Some xs -> at_index xs n = Some y ->
    object_store γ h rs -∗ slot None -∗
    (object_store γ h (rs ⊎ {[+ y +]}) -∗ slot None -∗ root γ y -∗ Φ (Some y)) -∗
    run (tuple_acquire γ η exc) (x,n) Φ.
  Proof.
    iIntros (Hxs Hy) "Hs He Hk".
    iDestruct (store_closed with "Hs") as %Hclosed.
    have Hhit : tuple_probe h (x,n) = Some (Some y) by rewrite (tuple_probe_at h x xs n Hxs) Hy.
    iApply (run_graph_read γ tuple_probe _ _ _ _ _ Hhit with "Hs"). iIntros "Hs".
    iApply (run_pin γ _ _ _ _ (tuple_hit_live h x xs n y Hclosed Hxs Hy) with "Hs").
    iIntros "Hs Hy". by iApply ("Hk" with "Hs He Hy").
  Qed.

  Lemma tuple_miss_roots h rs x xs n Φ :
    read_tuple h x = Some xs -> at_index xs n = None -> live h exc ->
    object_store γ h rs -∗ slot None -∗
    (object_store γ h (rs ⊎ {[+ exc +]}) -∗ slot (Some exc) -∗ Φ None) -∗
    run (tuple_acquire γ η exc) (x,n) Φ.
  Proof.
    iIntros (Hxs Hmiss Hexc) "Hs He Hk".
    have Hnone : tuple_probe h (x,n) = Some None by rewrite (tuple_probe_at h x xs n Hxs) Hmiss.
    iApply (run_graph_read γ tuple_probe _ _ _ _ _ Hnone with "Hs"). iIntros "Hs".
    iApply (run_install γ η _ _ _ _ Hexc with "Hs He").
    iIntros "Hs He". by iApply ("Hk" with "Hs He").
  Qed.

  Variable m : Z.
  Variable cls : Id.

  Lemma sequence_hit_roots h rs x xs n y Φ :
    exact_tuple m cls h x xs -> at_index xs (tuple_index xs n) = Some y ->
    object_store γ h rs -∗ slot None -∗
    (object_store γ h (rs ⊎ {[+ y +]}) -∗ slot None -∗ root γ y -∗ Φ (Some y)) -∗
    run (tuple_get γ η m exc) (x,n) Φ.
  Proof.
    iIntros (Hxs Hy) "Hs He Hk".
    iApply (run_graph_read γ (prepare_tuple m) _ _ _ _ _
      (prepare_exact m cls h x xs n Hxs) with "Hs").
    iIntros "Hs". by iApply (tuple_hit_roots _ _ _ _ _ _ _ (proj1 Hxs) Hy with "Hs He Hk").
  Qed.

  (* The indicator can contain the same exception object as an
     application root. Clearing removes exactly the new occurrence. *)
  Lemma recover_tuple_miss h rs x xs n d :
    read_tuple h x = Some xs -> at_index xs n = None -> object_at h exc d ->
    object_store γ h rs -∗ slot None -∗
    run (tuple_acquire γ η exc) (x,n) (λ v, ⌜v = None⌝ ∗
      run (graph_occurred γ η) tt (λ r, ⌜r = Some (class_id d)⌝ ∗
        run (graph_clear γ η) tt (λ _, object_store γ h rs ∗ slot None)))%I.
  Proof.
    iIntros (Hxs Hmiss Hd) "Hs He".
    iApply (tuple_miss_roots _ _ _ _ _ _ Hxs Hmiss (ex_intro _ d Hd) with "Hs He").
    iIntros "Hs He". iSplit; first done.
    iApply (run_probe_installed γ η _ _ _ _ _ Hd with "Hs He").
    iIntros "Hs He". iSplit; first done.
    iApply (run_clear_installed with "Hs He"). iIntros "Hs He".
    have Hrs : (rs ⊎ {[+ exc +]}) ∖ {[+ exc +]} = rs.
    { apply gmultiset_eq. intros y. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    iEval (rewrite Hrs) in "Hs". by iFrame.
  Qed.
End Accounting.
