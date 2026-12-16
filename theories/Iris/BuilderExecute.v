From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Modules ImportCache CacheProgram
  CacheBuilder CacheBuilderRun.
From SnakeEyes.Iris Require Import Contract Methods Ownership RegisteredReply RegisteredStorage
  CountedTransition CacheInsert RegisteredBuilder BuilderBytes Realization.
Require SnakeEyes.Iris.RegisteredResult.

Section Execute.
  Context `{Countable Id} {S : Type}.
  Variable b : builder S Id.
  Variable d : Id.
  Variable pool : object_heap Id.
  Local Notation p := (callbacks b).
  Local Notation result := (api_result Id Id).

  (* Explicit cleanup of the caller's strong return. The pending
     exception belongs to the runtime and survives a failed call. *)
  Definition closing (out : result) (s : S) :=
    match out with Returned x => dispose p x None s | Raised _ => s end.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (counted γ pool η).
  Local Notation outer := (pinned (registered γ pool η) hold d).

  Definition delivered rs (out : result) s :=
    (hold d ∗ success_refs hold out ∗
      state s (register rs (issued Some out)) (pending out))%I.

  Theorem run_builder input s rs out next :
    supported b d pool -> bytes b input s = (out,next) ->
    outer (s,rs) None ==∗ delivered rs out next.
  Proof.
    iIntros (Hok Hanswer) "Hw".
    iMod (BuilderBytes.execute b d pool γ η input (s,rs) Hok with "Hw")
      as (r last Hrun) "[Hout [Hd Hw]]".
    destruct Hok as [(_ & _ & _ & Hinit & _) [_ Hdecode]].
    apply (bytes_ok b Hinit Hdecode input s rs) in Hrun.
    rewrite Hanswer in Hrun. destruct Hrun as [-> ->]. by iFrame.
  Qed.

  Lemma release_delivered rs out next :
    delivered rs out next ==∗ outer (closing out next,rs) (pending out).
  Proof.
    iIntros "[Hd H]".
    iMod (RegisteredResult.release_root p γ pool η rs out next with "H") as "Hw".
    by iFrame.
  Qed.

  Corollary run_closed input s rs out next :
    supported b d pool -> bytes b input s = (out,next) ->
    outer (s,rs) None ==∗ outer (closing out next,rs) (pending out).
  Proof.
    iIntros (Hok Hanswer) "Hw".
    iMod (run_builder _ _ _ _ _ Hok Hanswer with "Hw") as "H".
    iApply (release_delivered with "H").
  Qed.
End Execute.
