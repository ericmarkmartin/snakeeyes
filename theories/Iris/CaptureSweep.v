From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing ReplyRoots.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition
  RegisteredResult RegisteredTake RegisteredSweep.

(* Capture a pending exception by ownership transfer, or retain the
   original successful result. Taking the exception changes the holder
   of its root, leaving the reachability computation unchanged. *)
Section Sweep.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable h : object_heap Id.
  Variable s : S.
  Variable rs : gmultiset Id.
  Variable out : api_result Id Id.
  Local Notation facts h := (group_facts γ (records h)).
  Local Notation store h := (counted γ h η).
  Local Notation answer := (returned γ h η rs out s).
  Local Notation reply := (reply_id out).
  Local Notation active := (reply_roots rs out).
  Local Notation mid := (sweep h active).
  Local Notation last := (sweep mid rs).

  Definition retained :=
    (facts mid ∗ root γ reply ∗ store mid s active None ∗
      retired_facts γ (candidates h active))%I.

  Theorem capture_first : facts h -∗ answer ==∗ retained.
  Proof.
    iIntros "Hfacts Hr".
    iMod (RegisteredTake.capture γ h η rs out s with "Hr") as "Hr".
    iMod (sweep_returned γ η h s rs (Returned reply) with "Hfacts Hr")
      as "(Hfacts & [Hreply Hw] & Hd)".
    iModIntro. by iFrame.
  Qed.

  Theorem sweep_first : facts h -∗ answer ==∗ retained.
  Proof.
    iIntros "Hfacts Hr".
    iMod (sweep_returned γ η h s rs out with "Hfacts Hr") as "H".
    iEval (rewrite (RegisteredTake.balance rs out)) in "H".
    iDestruct "H" as "(Hfacts & Hr & Hd)".
    iMod (RegisteredTake.capture γ mid η rs out s with "Hr") as "[Hreply Hw]".
    iModIntro. by iFrame.
  Qed.

  Variable release : Id -> option Id -> S -> S.
  Definition closed :=
    (facts last ∗ store last (release reply None s) rs None ∗
      retired_facts γ (candidates h active) ∗
      retired_facts γ (candidates mid rs))%I.

  (* Once captured, either branch transfers a caller-owned occurrence.
     Dropping it no longer leaves an exception protecting the object. *)
  Theorem close : retained ==∗ closed.
  Proof.
    iIntros "(Hfacts & Hreply & Hw & Hfirst)".
    iMod (close_returned γ η release mid s rs (Returned reply)
      with "Hfacts [Hreply Hw]") as "(Hfacts & Hw & Hsecond)"; first by iSplitL "Hreply".
    iModIntro. by iFrame.
  Qed.
End Sweep.
