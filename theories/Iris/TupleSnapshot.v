From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects TupleSnapshot.
From SnakeEyes.Iris Require Import Contract Realization Ownership RootList.

Section Snapshot.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable cls : Id.
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (p src : option Id) (xs : list Id).

  (* The input loan includes the exact built-in class, so user-defined
     iteration on a tuple subclass cannot be bypassed by this rule. *)
  Definition tuple_source (q : Qp) p src : iProp Σ :=
    (⌜p = src⌝ ∗ match src with
    | None => emp
    | Some x => root γ x ∗ ∃ d xs, object_fact γ x q d ∗
        ⌜class_id d = cls /\ kind d = TupleItems xs⌝
    end)%I.

  Lemma input_current q p src h rs :
    object_store γ h rs -∗ tuple_source q p src -∗
    ⌜exists xs, source_items cls h src = Some xs⌝.
  Proof.
    iIntros "Hs [_ H]". destruct src as [x|]; last by iPureIntro; exists [].
    iDestruct "H" as "[_ H]". iDestruct "H" as (d xs) "[Hd %Htuple]".
    iDestruct (object_lookup with "Hs Hd") as %Hd. iPureIntro.
    exists xs. apply source_exact. by exists d.
  Qed.

  (* One pin per occurrence, including duplicate items. Null inputs
     need no object and return the empty sequence of pins. *)
  Definition snapshot : binding Σ (option Id) (list Id).
  Proof.
    refine {| run := λ src Φ, (∃ h rs xs, ⌜source_items cls h src = Some xs⌝ ∗
      object_store γ h rs ∗ (object_store γ h (rs ⊎ list_to_set_disj xs) -∗
        list_roots γ xs -∗ Φ xs))%I |}.
    iIntros (src Φ Ψ) "H Hk". iDestruct "H" as (h rs xs Hread) "[Hs H]".
    iExists h,rs,xs. iFrame. iSplit; first done.
    iIntros "Hs Hxs". iApply "Hk". by iApply ("H" with "Hs Hxs").
  Defined.

  Lemma realize_snapshot : realizable snapshot.
  Proof.
    iIntros (src Φ) "H". iDestruct "H" as (h rs xs Hread) "[Hs Hk]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iMod (acquire_list_roots γ h rs xs (source_live _ _ _ _ Hclosed Hread)
      with "Hs") as "[Hs Hxs]".
    iModIntro. iExists xs. by iApply ("Hk" with "Hs Hxs").
  Qed.

  Lemma run_snapshot h rs src xs (Φ : list Id -> iProp Σ) :
    source_items cls h src = Some xs ->
    object_store γ h rs -∗
    (object_store γ h (rs ⊎ list_to_set_disj xs) -∗ list_roots γ xs -∗ Φ xs) -∗
    run snapshot src Φ.
  Proof. iIntros (Hread) "Hs Hk". iExists h,rs,xs. by iFrame. Qed.
End Snapshot.
