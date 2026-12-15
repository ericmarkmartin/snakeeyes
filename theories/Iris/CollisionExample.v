From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Number SequenceStorage
  DictWalk DictStorage SetStorage SetFactory Collections DictCollision CollisionFactory
  CollisionTrace CollisionCount Length CheckGraph HashInteger.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator GraphRoots
  DictStorage SetStorage SetState SetFactory ObjectCall CollisionStorage PopulateSet
  CollisionFactory FactoryExample MergeDictionary CollisionRun.

(* Reuse the dictionary graph with a deleted first cell and a
   self-reference. Give it a third live entry to be skipped by the
   callback. The historical projection for this test is constant. *)
Definition scenario := CollisionProfile example_classes 10 11 12 7 8 ltac:(discriminate) 4 6.
Definition extended := cells ++ [Some (9,11)].
Definition before := SetWorld (put_dictionary (mapping source) 11 header extended) ∅.
Local Notation common := (callback_hash domain64 7).
Local Notation last mode frozen := (result scenario common mode before frozen).

Lemma available : SetFactory.prepared example_classes 12 before.
Proof. split; first done. intros []; apply check_class_exact; vm_compute; reflexivity. Qed.

Lemma eligible : CollisionFactory.ready scenario before.
Proof. split; first done. by exists 11,4,[Some (9,11)]. Qed.

Lemma empties_source mode frozen :
  stored_cells (mapping (last mode frozen)) 11 = Some [] /\
  stored_keys (last mode frozen) 12 = Some (residents mode 7 8).
Proof.
  split; last exact (stored_after scenario common mode frozen before).
  destruct mode as [[|]|], frozen; reflexivity.
Qed.

Section Example.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_mapG Σ nat (dictionary_entry nat), !ghost_mapG Σ nat (set_entry nat),
    !ghost_varG Σ (option nat)}.
  Variable base : collection_model (set_world nat) nat nat.
  Local Notation client γ := (CollisionFactory.input γ scenario 11 (Some 11)).
  Local Notation whole γ η κ ζ δ := (CollisionStorage.runtime γ η κ ζ δ scenario).
  Local Notation active γ η κ ζ δ := (CollisionStorage.active γ η κ ζ δ scenario).
  Local Notation maximum := (2^63 - 1)%Z.
  Local Notation output := (api_result (length_value maximum) nat).

  Lemma start :
    ⊢ |==> ∃ γ η κ ζ δ, whole γ η κ ζ δ before None ∗ client γ ∗ root γ 4.
  Proof.
    iMod MergeDictionary.bootstrap as (γ η κ ζ δ) "(Hv & Harg & Hreserve)".
    iDestruct "Hv" as "[_ H]". iDestruct "H" as (rs) "(Hs & He & Herr)".
    iDestruct "Harg" as "(_ & Hsrc & Hd)". iDestruct "Hd" as (h xs) "[_ Hd]".
    iDestruct (frame_dictionary γ η κ ζ source rs 11 header extended eq_refl
      with "Hs") as "[Hs Hclose]".
    iDestruct (dictionary_lookup with "Hs Hd") as %Hrow.
    change (Some (header,cells) = Some (h,xs)) in Hrow. injection Hrow as <- <-.
    iMod (put_dictionary_item Nat.eqb γ η κ _ _ _ _ _ true 9 11 with "Hs Hd")
      as (later) "(Hs & Hd & _)";
      [apply check_live_exact; done|apply check_live_exact; done|].
    iSpecialize ("Hclose" $! later with "Hs").
    iModIntro. iExists γ,η,κ,ζ,δ.
    iSplitR "Hsrc Hreserve".
    2: { iFrame "Hreserve". rewrite /CollisionFactory.input /PopulateSet.argument.
         by iFrame. }
    iSplitR "Hd"; last by iExists header,extended.
    iLeft. iSplit; last by iPureIntro; apply eligible.
    iSplit; first by iPureIntro; apply available. iExists later. by iFrame.
  Qed.

  Lemma direct mode frozen :
    ⊢ |==> ∃ γ η κ ζ δ out v, ⌜out = returned scenario mode⌝ ∗
      result_reference (@eq (option nat)) (graph_handle γ) out v ∗
      client γ ∗ root γ 4 ∗ active γ η κ ζ δ (last mode frozen) (pending out).
  Proof.
    iMod start as (γ η κ ζ δ) "(Hw & Hp & He)".
    iMod (run_new γ η κ ζ δ scenario common mode base before frozen available eligible
      with "Hp Hw") as (out v Hout) "(Href & Hp & Hw)".
    iModIntro. iExists γ,η,κ,ζ,δ,out,v. by iFrame.
  Qed.

  Lemma observe mode frozen :
    ⊢ |==> ∃ γ η κ ζ δ (out : output),
      ⌜(encode_result length_Z (-1)%Z out).1 = CollisionCount.answer mode /\
        pending out = pending (returned scenario mode)⌝ ∗
      client γ ∗ root γ 4 ∗ active γ η κ ζ δ (last mode frozen) (pending out).
  Proof.
    iMod start as (γ η κ ζ δ) "(Hw & Hp & He)".
    iMod (run_count γ η κ ζ δ scenario common mode base maximum before frozen
      ltac:(done) available eligible with "Hp Hw") as (out Hout) "(Hp & Hw)".
    iModIntro. iExists γ,η,κ,ζ,δ,out. by iFrame.
  Qed.

  (* Recover the candidate from the pending exception after the
     dictionary has lost its edge and the insertion has dropped the
     pin. Keep this separate root through the failed retry. *)
  Lemma take_then_retry frozen :
    ⊢ |==> ∃ γ η κ ζ δ (failed retry : output),
      ⌜failed = Raised 8 /\ retry = Raised 4⌝ ∗
      client γ ∗ root γ 4 ∗ root γ 8 ∗ active γ η κ ζ δ (last None frozen) (pending retry).
  Proof.
    iMod (observe None frozen) as (γ η κ ζ δ out [_ Hpending]) "(Hp & He & [Hw Hd])".
    have Hout : out = Raised 8 by destruct out; [discriminate|injection Hpending as ->].
    subst out.
    iPoseProof (graph_take_spec γ δ SetState.heap (SetState.extra γ η κ ζ 12 4)) as "#Htake".
    iPoseProof ("Htake" $! (last None frozen) (Some 8) with "Hw") as "H".
    iMod (realize_take γ δ tt _ with "H") as (v) "[Href Hw]".
    iDestruct (reference_exact with "Href") as "[-> Hkey]".
    iMod (run_retry γ η κ ζ δ scenario common None base maximum
      (last None frozen) (negb frozen) with "Hp [Hw Hd]") as (retry ->) "[Hp Hw]"; first by iFrame.
    iModIntro. iExists γ,η,κ,ζ,δ,(Raised 8),(Raised 4). by iFrame.
  Qed.
End Example.
