From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects SequenceStorage DictStorage SetStorage
  HashProbe SetRemoval LinearSet SetFactory DictCollision CollisionFactory.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  Realization SequenceStorage DictStorage SetStorage SetExchange SetState DictionaryState
  ReleaseAll DictRealization SetFactory FactoryFamily.
Require SnakeEyes.Iris.HashReentry.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Local Notation drop := (drop_input γ).
  Local Notation drain := (drain_binding drop).
  Local Notation pin := (graph_pin γ).
  Implicit Types (w : state) (x key : Id) (err : option Id) (frozen : bool).

  Local Notation dict := (dictionary_store γ η κ).
  Local Notation fact x := (dictionary_fact γ κ x 1).
  Definition exclusive x := (∃ h xs, fact x h xs)%I.

  (* Read and detach the entire current contents before running any
     release. Each old reference is returned as a separate root. *)
  Definition detach : binding Σ Id (list Id).
  Proof.
    refine {| run := λ x Φ, (∃ d rs h xs, dict d rs ∗ fact x h xs ∗
      (∀ more, dict (put_dictionary d x h []) more -∗ fact x h [] -∗
        roots γ (cell_refs xs) -∗ Φ (cell_refs xs)))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs) "(Hs & Hd & H)".
    iExists w,rs,h,xs. iFrame. iIntros (more) "Hs Hd Hkeys".
    iApply "Hk". by iApply ("H" with "Hs Hd Hkeys").
  Defined.

  Definition flush : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, run detach x (λ keys, run drain keys Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand detach with "H").
    iIntros (keys) "H". by iApply (run_wand drain with "H Hk").
  Defined.

  Lemma realize_detach : realizable detach.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (w rs h xs) "(Hs & Hd & H)".
    iMod (detach_dictionary with "Hs Hd") as (more) "(Hs & Hd & Hkeys & _)".
    iModIntro. iExists (cell_refs xs). by iApply ("H" with "Hs Hd Hkeys").
  Qed.

  Lemma realize_flush : realizable flush.
  Proof.
    iIntros (x Φ) "H". iMod (realize_detach x _ with "H") as (keys) "H".
    by iApply (realize_drain drop (realize_drop_input γ) keys).
  Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable p : collision_profile Id.
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation exc := (memory_error p).
  Local Notation classes := (set_types p).
  Local Notation vacant := (reservation γ η κ ζ classes target δ exc).
  Local Notation installed := (set_runtime γ η κ ζ δ target exc).
  Local Notation here w := (table w target).

  Definition active w err := (installed w err ∗ exclusive src)%I.
  Definition runtime w err :=
    (((vacant w err ∗ ⌜CollisionFactory.ready p w⌝) ∨ installed w err) ∗ exclusive src)%I.

  Lemma expose w err :
    registered w target -> runtime w err -∗ active w err.
  Proof.
    iIntros (Hreg) "[H $]".
    iApply (present_target γ η κ ζ δ classes target exc w err Hreg).
    iDestruct "H" as "[[Hv _]|Hi]"; [by iLeft|by iRight].
  Qed.

  Lemma restore w err : active w err -∗ runtime w err.
  Proof. iIntros "[H $]". by iRight. Qed.

  Lemma pin_resident w key Φ :
    key ∈ members (here w) ->
    installed w None -∗ (hold key -∗ installed w None -∗ Φ (Some key)) -∗
    run pin (Some key) Φ.
  Proof.
    iIntros (Hin) "Hw Hk".
    iAssert (⌜live (SetState.heap w) key⌝)%I as %Hlive.
    { rewrite SetState.state_storage. iDestruct "Hw" as (rs h payload) "(Hs & Hx & _)".
      iDestruct (set_lookup with "Hs Hx") as %Htable.
      iDestruct (keys_live with "Hs Hx") as %Hlive. iPureIntro.
      rewrite /table (known_current _ _ _ _ Htable) in Hin. exact (Hlive key Hin). }
    iDestruct "Hw" as "[Hg Hrest]". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_pin _ _ _ _ _ Hlive with "Hs"). iIntros "Hs Hkey".
    iApply ("Hk" with "Hkey"). iFrame "Hrest". iExists _. by iFrame.
  Qed.

  Lemma run_flush w Φ :
    active w None -∗ (active (emptied src w) None -∗ Φ tt) -∗ run flush src Φ.
  Proof.
    iIntros "[Hw Hd] Hk". iDestruct "Hd" as (h xs) "Hd".
    iEval (rewrite SetState.state_storage) in "Hw".
    iDestruct "Hw" as (rs hdr payload) "(Hs & Hx & Hexc & He)".
    iAssert (⌜sets w !! src = None /\ dictionaries (mapping w) !! src = Some (h,xs)⌝)%I
      as %[Hfree Hrow].
    { iDestruct "Hs" as "(Hs & _ & %Hconsistent)".
      iDestruct (dictionary_lookup with "Hs Hd") as %Hd.
      iPureIntro. split; last done.
      destruct (sets w !! src) as [[head old]|] eqn:Hset; last done.
      by rewrite (proj1 (proj2 (Hconsistent _ _ _ Hset))) in Hd. }
    iDestruct (frame_dictionary _ _ _ _ _ _ src h [] Hfree with "Hs") as "[Hs Hclose]".
    iExists (mapping w),rs,h,xs. iFrame "Hs Hd". iIntros (more) "Hs Hd Hkeys".
    iSpecialize ("Hclose" $! more with "Hs").
    iPoseProof (HashReentry.discard_all γ η κ ζ δ target exc (cell_refs xs) (emptied src w)
      with "Hkeys [Hclose Hx Hexc He]") as "H".
    { rewrite SetState.state_storage /emptied Hrow. iExists more,hdr,payload. by iFrame. }
    iApply (run_wand drain with "H"). iIntros ([]) "Hw".
    iApply "Hk". iFrame "Hw". by iExists h,[].
  Qed.
End Storage.
