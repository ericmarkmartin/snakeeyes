From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import GCLinks GCTrackFrame GCTrack.

Local Open Scope Z_scope.

Section Links.
  Context `{!refinedcG Σ}.

  (* Isolate the closing pair of the circular list. The caller may
     append several objects or undo an insertion before closing it. *)
  Definition gc_prefix head start objects tail :=
    (∀ suffix, gc_chain head tail suffix -∗ gc_chain head start (objects ++ suffix))%I.

  Lemma split_gc_tail head start objects :
    gc_chain head start objects -∗
    ∃ tail, gc_tail head tail ∗ gc_prefix head start objects tail.
  Proof.
    iInduction objects as [|x xs] "IH" forall (start).
    - iIntros "Htail". iExists start. iFrame. by iIntros (ys) "$".
    - iIntros "(Hnext & Hprev & Hxs)".
      iDestruct ("IH" with "Hxs") as (tail) "[Htail Hclose]".
      iExists tail. iFrame "Htail". iIntros (ys) "Hys".
      simpl. iFrame "Hnext Hprev". by iApply "Hclose".
  Qed.

  (* Forgetting a pointer tag is sound. Recovering one from its
     unsigned address would not justify a later pointer load. *)
  Lemma previous_address node pred :
    link_cell node PreviousLink (Pointer pred) -∗ back_link node pred.
  Proof.
    iIntros "(#Hb & %Ha & %v & %Hv & Hcell)". destruct Hv as [Hv _].
    iExists 0. iSplit; first done. iSplit; first done. iSplit; first done.
    iExists v. by iFrame.
  Qed.

  Lemma insertion_chain head tail p :
    insertion Pointer head tail p -∗ gc_chain head tail [p].
  Proof.
    iIntros "(Htail & Hnext & Hprev)".
    simpl. iFrame "Htail Hnext". by iApply previous_address.
  Qed.

  Definition newest_node head objects p :=
    (∃ tail, gc_prefix head head objects tail ∗ insertion Pointer head tail p)%I.

  Definition removable_node head remaining p :=
    (∃ succ pred, insertion Pointer succ pred p ∗
      (gc_tail succ pred -∗ gc_generation head remaining))%I.

  Lemma close_newest head objects p :
    newest_node head objects p -∗ gc_generation head (objects ++ [p]).
  Proof.
    iIntros "(%tail & Hclose & Hinsert)".
    iApply ("Hclose" $! [p]). by iApply insertion_chain.
  Qed.

  Lemma remove_newest head objects p :
    newest_node head objects p -∗ removable_node head objects p.
  Proof.
    iIntros "(%tail & Hclose & Hinsert)".
    iExists head, tail. iFrame. iIntros "Htail".
    iPoseProof ("Hclose" $! [] with "Htail") as "Hg". by rewrite app_nil_r.
  Qed.

  (* If q was appended behind p, p now has q as successor. Removing
     p must retain q with its predecessor repaired. No disjointness
     hypothesis on the starting head and tail is needed. *)
  Lemma extend_newest head objects p q :
    newest_node head objects p -∗
    gc_tail head (gc_head p) ∗
      (insertion Pointer head (gc_head p) q -∗ removable_node head (objects ++ [q]) p).
  Proof.
    iIntros "(%tail & Hclose & Htail & Hnext & Hprev)".
    iFrame "Htail". iIntros "(Hend & Hp & Hq)".
    iExists (gc_head q), tail. iFrame "Hq Hp Hnext Hprev".
    iIntros "Htail". iApply ("Hclose" $! [q]).
    iApply insertion_chain. iDestruct "Htail" as "[Hq Hnext]". by iFrame.
  Qed.
End Links.
