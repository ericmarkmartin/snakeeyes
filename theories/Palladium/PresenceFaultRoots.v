From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership RootList Tracing MethodGraph TracingUpdates.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine
  ExpressionOwnership ExpressionGraph SavedGlobalModel GetterHeap PresenceGraph
  PresenceProgram PresenceRoots PresenceFailure.

Module FaultRoots.
  Import Watched WatchCall FailedRead.
  Definition held := test_roots CheckPresence true.
  Definition keep why := match why with MissingField => [] | OtherFailure => [7] end.
  Definition exported why := result_roots (FailedRead.answer why).

  Section Root.
    Context `{!objectsG Σ nat}.
    Variable γ : object_names.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation mid := (FailedRead.changed).

    (* The descriptor first removes its class edge. Its reference in
       the keep argument and the caller's other roots all survive. *)
    Lemma raised why :
      frame held initial None ==∗ frame (error why :: held) mid (Some (error why)).
    Proof.
      rewrite !tracing_frame list_roots_cons list_to_set_disj_cons.
      iIntros "(Hs & _ & Hres & Hheld)".
      have Howner : object_at starting 1 (owner_record (Installed false)) by done.
      have Hnew : live starting 11 by exists (global_plain []).
      have Hexc : live detached (error why) by destruct why; exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ read_key _ Howner Hnew with "Hs") as "Hs".
      iMod (traced_root _ _ _ _ Hexc with "Hs") as "[Hs He]".
      iModIntro. rewrite (comm_L _ {[+ error why +]}) assoc_L.
      iSplitL "Hs"; first iExact "Hs". by iFrame.
    Qed.

    Lemma filter why :
      frame (error why :: held) mid (Some (error why)) ==∗
      frame (keep why ++ held) mid (pending (raw why)).
    Proof.
      destruct why; last by iIntros "$".
      iIntros "H".
      iMod (release_temporaries γ heap policy [] [15] held mid (Some 15) with "H") as "H".
      iModIntro. by rewrite /protected_frame /tracing_policy /retirement.
    Qed.

    Lemma optional why :
      frame held initial None ==∗ frame (keep why ++ held) mid (pending (raw why)).
    Proof.
      iIntros "H". iMod (raised why with "H") as "H". by iApply (filter why).
    Qed.

    Lemma support why :
      ⊢ supports_expression γ heap policy held initial
        (lift_value ObjectValue (FailedRead.invoke why 3 [2;6])).
    Proof.
      iApply (supports_exact _ _ _ _ _ _ _ _
        (lift_value_at ObjectValue _ _ _ _ (FailedRead.test_at why))).
      iIntros "H". iMod (optional why with "H") as "H".
      destruct why; last done.
      iApply (acquire_temporaries _ _ _ [27] with "H").
      constructor; [apply (booleans _ false)|done].
    Qed.
  End Root.
End FaultRoots.
