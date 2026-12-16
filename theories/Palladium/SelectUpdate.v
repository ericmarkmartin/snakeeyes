From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Collection Tracing.
From SnakeEyes.Iris Require Import Ownership SequenceStorage Collection Tracing.
From SnakeEyes.Palladium Require Import Language Binding Sequences Length Analysis AbstractCalls
  TruthSequence TruthFallback SequenceImport.

Section Effects.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable table : gmap Id boolean_method.
  Variable w : sequence_state Id.
  Variable x : Id.
  Variable hd : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Hypothesis valid : consistent (storage w).
  Hypothesis row : payloads (storage w) !! x = Some (hd,Published family items).
  Local Notation test := (question limit fault table tt).

  Definition test_enabled :=
    ∀ method, bool_lookup table w x = Some method -> allowed family (behavior method) = true.

  Lemma question_progress : test_enabled -> enabled test x w.
  Proof.
    intros Hen. destruct (bool_lookup table w x) as [method|] eqn:Hmethod.
    - destruct (call_progress fault x hd family items w valid row _ (Hen _ Hmethod))
        as (out & after & Hrun).
      exists (finish_boolean fault (answer method) out), after.
      apply (boolean_selected _ _ _ _ _ _ _ _ Hmethod). by exists out.
    - exists (fallback limit fault w x), w. by apply fallback_selected.
  Qed.

  (* A failed boolean conversion can follow a successful hook.
     Preserve that change even when the selected result is an error. *)
  Lemma question_change r after :
    test x w r after ->
    (∀ e, r = Raised e -> e = fault) ∧
    ∃ ys, payload_change x hd family items w ys (storage after).
  Proof.
    destruct (bool_lookup table w x) as [[f b]|] eqn:Hmethod.
    - rewrite (boolean_selected _ _ _ _ _ _ _ _ Hmethod).
      intros (out & Ha & ->).
      have Hchange := call_change fault x hd family items w valid row
        TrackUpdates f None out after I Ha.
      destruct out as [[]|e].
      + split; last by exists (next_items f x items); apply Hchange.
        by destruct b; intros z Hz; inversion Hz.
      + destruct Hchange as (_ & -> & ->). split; first by intros z Hz; inversion Hz.
        exists items. constructor.
    - rewrite (fallback_selected _ _ _ _ _ _ _ Hmethod). intros [-> ->].
      split; first by intros e; apply fallback_failure. exists items. constructor.
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  (* A snapshot contains both the object record and the published
     storage table. When the method writes, both entries must change. *)
  Lemma update_snapshot γ η rs ys after :
    payload_change x hd family items w ys after ->
    root γ x -∗ sequence_store γ η (storage w) rs -∗
    sequence_snapshot γ η (storage w) ==∗
    root γ x ∗ sequence_store γ η after rs ∗ sequence_snapshot γ η after.
  Proof.
    iIntros (Hchange) "Hx Hs [Hfacts Hrows]".
    have Hrecord := valid _ _ _ row.
    have Hlookup : records (objects w) !! x = Some (sequence_record hd (Published family items))
      by rewrite /records lookup_omap Hrecord.
    iDestruct (big_sepM_insert_acc _ _ _ _ Hlookup with "Hfacts") as "[Hd Hreplace]".
    iDestruct (big_sepM_insert_acc _ _ _ _ row with "Hrows") as "[He Hclose]".
    iMod (update_payload limit fault γ η x hd family items w ys after rs Hchange
      with "Hx Hs [$He $Hd]") as "(Hx & Hs & Hd & He)".
    iModIntro. iFrame "Hx Hs".
    iSpecialize ("Hreplace" with "Hd"). iSpecialize ("Hclose" with "He").
    destruct Hchange as [| -> | -> ].
    - iEval (rewrite (insert_id _ _ _ Hlookup)) in "Hreplace".
      iEval (rewrite (insert_id _ _ _ row)) in "Hclose". by iFrame.
    - rewrite /sequence_snapshot /group_facts /payload_permissions /records /= omap_insert /=.
      by iFrame.
    - rewrite /sequence_snapshot /group_facts /payload_permissions /records /= omap_insert /=.
      by iFrame.
  Qed.
End Effects.
