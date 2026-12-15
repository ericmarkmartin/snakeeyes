From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ExitCallbacks.
From SnakeEyes.Iris Require Import Contract ExitCallbacks.

Section Storage.
  Context {W F : Type} `{!ghost_mapG Σ nat (option F)}.
  Variable ops : exit_model W F.
  Variable host : W -> iProp Σ.
  Variable completed : F -> iProp Σ.
  Variable execute : binding Σ F unit.
  Implicit Types (γ : gname) (f : F) (fs : list F) (P : iProp Σ) (n : nat).

  (* The log is chronological, so a push preserves the position of
     every existing receipt. Its last reserved key seals the stack. *)
  Definition history fs : gmap nat (option F) := map_seq 0 (Some <$> reverse fs).

  Definition stack_store γ fs : iProp Σ :=
    (⌜(length fs <= exit_capacity)%nat⌝ ∗ ghost_map_auth γ 1 (history fs) ∗
      jobs ops host completed execute fs)%I.
  Definition receipt γ n f : iProp Σ := (n ↪[γ]□ Some f)%I.
  Definition accepted γ f : iProp Σ := (∃ n, receipt γ n f)%I.
  Definition sealed γ : iProp Σ := (exit_capacity ↪[γ]□ (None : option F))%I.
  Definition archive γ fs : iProp Σ :=
    ghost_map_auth γ 1 (<[exit_capacity := (None : option F)]> (history fs)).

  Global Instance accepted_persistent γ f : Persistent (accepted γ f).
  Proof. apply _. Qed.
  Global Instance sealed_persistent γ : Persistent (sealed γ).
  Proof. apply _. Qed.

  Lemma history_unused fs n :
    (length fs <= n)%nat -> history fs !! n = None.
  Proof. intros Hle. by rewrite /history lookup_map_seq_0 lookup_ge_None length_fmap length_reverse. Qed.

  Lemma history_push f fs :
    history (f :: fs) = <[length fs := Some f]> (history fs).
  Proof.
    by rewrite /history reverse_cons fmap_app map_seq_snoc length_fmap length_reverse.
  Qed.

  Lemma allocate_stack :
    ⊢ |==> ∃ γ, stack_store γ [].
  Proof.
    iMod (ghost_map_alloc_empty (K:=nat) (V:=option F)) as (γ) "H".
    iModIntro. iExists γ. rewrite /stack_store /history /jobs big_sepL_nil /=.
    iSplit; first (iPureIntro; unfold exit_capacity; lia). by iFrame.
  Qed.

  Lemma register_exit γ fs f P w ok after :
    exit_stack ops w = fs -> registration ops f w ok after ->
    stack_store γ fs -∗ callback ops host completed execute f P -∗ P ==∗
    stack_store γ (exit_stack ops after) ∗
      offered ops host (accepted γ) completed execute f P ok.
  Proof.
    iIntros (Hstack (_ & _ & Hpush)) "Hs Hcb HP".
    have Hsize := push_bounded _ _ _ _ Hpush.
    destruct Hpush as (_ & Hok & Hafter). rewrite Hstack in Hafter. rewrite Hafter.
    destruct ok; last by iModIntro; iFrame.
    iDestruct "Hs" as "(_ & Hlog & Hjobs)".
    iMod (ghost_map_insert_persist (length fs) (Some f) with "Hlog")
      as "[Hlog Hreceipt]"; first by apply history_unused.
    iModIntro. iSplitR "Hreceipt"; last by iExists _.
    rewrite /stack_store history_push /jobs big_sepL_cons. iFrame "Hlog Hjobs".
    iSplit; first by rewrite Hafter in Hsize. iExists P. by iFrame.
  Qed.

  Lemma seal_stack γ fs :
    stack_store γ fs ==∗ archive γ fs ∗ sealed γ ∗ jobs ops host completed execute fs.
  Proof.
    iIntros "(%Hbound & Hlog & Hjobs)".
    iMod (ghost_map_insert_persist exit_capacity (None : option F) with "Hlog")
      as "[Hlog Hsealed]"; first by apply history_unused.
    iModIntro. by iFrame.
  Qed.

  Lemma seal_excludes_registration γ fs :
    sealed γ -∗ stack_store γ fs -∗ False.
  Proof.
    iIntros "Hsealed (%Hbound & Hlog & _)".
    iDestruct (ghost_map_lookup with "Hlog Hsealed") as %Hclosed.
    by rewrite (history_unused _ _ Hbound) in Hclosed.
  Qed.

  Lemma archived_receipt γ fs n f :
    archive γ fs -∗ receipt γ n f -∗ ⌜reverse fs !! n = Some f⌝.
  Proof.
    iIntros "Hlog Hreceipt".
    iDestruct (ghost_map_lookup with "Hlog Hreceipt") as %Hlookup.
    iPureIntro. destruct (decide (n = exit_capacity)) as [->|Hne].
    - by rewrite lookup_insert_eq in Hlookup.
    - rewrite lookup_insert_ne in Hlookup; last done.
      rewrite /history in Hlookup.
      rewrite lookup_map_seq_0 list_lookup_fmap in Hlookup.
      destruct (reverse fs !! n) eqn:Hf; by inversion Hlookup.
  Qed.

  Lemma accepted_in_archive γ fs f :
    archive γ fs -∗ accepted γ f -∗ ⌜f ∈ fs⌝.
  Proof.
    iIntros "Hlog H". iDestruct "H" as (n) "Hreceipt".
    iDestruct (archived_receipt with "Hlog Hreceipt") as %Hlookup.
    iPureIntro. apply elem_of_reverse, list_elem_of_lookup. by exists n.
  Qed.

  Lemma sealed_drain γ w pop flush :
    stack_store γ (exit_stack ops w) -∗ pop_spec ops host pop -∗ flush_spec ops host flush -∗
    host w ==∗ drain_wp execute pop flush (exit_stack ops w)
      (∃ after, ⌜drain ops w after⌝ ∗ results completed (exit_stack ops w) ∗
        host after ∗ archive γ (exit_stack ops w) ∗ sealed γ)%I.
  Proof.
    iIntros "Hs Hpop Hflush Hw".
    iMod (seal_stack with "Hs") as "(Hlog & Hsealed & Hjobs)". iModIntro.
    iApply (drain_continuation ops host completed execute pop flush _ _ _ eq_refl
      with "Hpop Hflush Hjobs Hw [Hlog Hsealed]").
    iIntros (after Hdrain) "Hresults Hw". iExists after. by iFrame.
  Qed.
End Storage.
