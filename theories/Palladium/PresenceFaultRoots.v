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

    (* The class entry is replaced before the exception is installed.
       This preserves every caller root, including any aliases of
       the old entry held as arguments or intermediate operands. *)
    Section Caller.
    Variable roots : list nat.
    Lemma raised_at why :
      frame roots initial None ==∗ frame (error why :: roots) mid (Some (error why)).
    Proof.
      rewrite !tracing_frame list_roots_cons list_to_set_disj_cons.
      iIntros "(Hs & _ & Hres & Hroots)".
      have Howner : object_at starting 1 (owner_record (Installed false)) by done.
      have Hnew : live starting 11 by exists (global_plain []).
      have Hexc : live detached (error why) by destruct why; exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ read_key _ Howner Hnew with "Hs") as "Hs".
      iMod (traced_root _ _ _ _ Hexc with "Hs") as "[Hs He]".
      iModIntro. rewrite (comm_L _ {[+ error why +]}) assoc_L.
      iSplitL "Hs"; first iExact "Hs". by iFrame.
    Qed.

    Lemma filter_at why :
      frame (error why :: roots) mid (Some (error why)) ==∗
      frame (keep why ++ roots) mid (pending (raw why)).
    Proof.
      destruct why; last by iIntros "$".
      iIntros "H".
      iMod (release_temporaries γ heap policy [] [15] roots mid (Some 15) with "H") as "H".
      iModIntro. by rewrite /protected_frame /tracing_policy /retirement.
    Qed.

    Lemma optional_at why :
      frame roots initial None ==∗ frame (keep why ++ roots) mid (pending (raw why)).
    Proof.
      iIntros "H". iMod (raised_at why with "H") as "H". by iApply (filter_at why).
    Qed.

    Lemma support_at why (action : effect world nat nat) :
      effect_at action initial (result why) mid ->
      ⊢ supports_expression γ heap policy roots initial
        (lift_value ObjectValue action).
    Proof.
      intros Haction. iApply (supports_exact _ _ _ _ _ _ _ _
        (lift_value_at ObjectValue _ _ _ _ Haction)).
      iIntros "H". iMod (optional_at why with "H") as "H".
      destruct why; last done.
      iApply (acquire_temporaries _ _ _ [27] with "H").
      constructor; [apply (booleans _ false)|done].
    Qed.
    End Caller.

    Lemma raised why :
      frame held initial None ==∗ frame (error why :: held) mid (Some (error why)).
    Proof. apply raised_at. Qed.

    Lemma filter why :
      frame (error why :: held) mid (Some (error why)) ==∗
      frame (keep why ++ held) mid (pending (raw why)).
    Proof. apply filter_at. Qed.

    Lemma optional why :
      frame held initial None ==∗ frame (keep why ++ held) mid (pending (raw why)).
    Proof. apply optional_at. Qed.

    Lemma support why :
      ⊢ supports_expression γ heap policy held initial
        (lift_value ObjectValue (FailedRead.invoke why 3 [2;6])).
    Proof. by apply (support_at _ why _ (FailedRead.test_at why)). Qed.
  End Root.
End FaultRoots.
