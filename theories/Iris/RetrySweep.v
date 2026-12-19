From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing RootRelease
  Result Effects CacheProgram.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedGraph
  Contract Methods RegisteredResult RegisteredSweep RegisteredRetry RootRelease
  GraphIndicator RegisteredProbe.

Section Saved.
  Context `{Countable Id}.
  Variable rs : gmultiset Id.
  Variable saved : option Id.
  Variable out : api_result Id Id.
  Variable h : object_heap Id.
  Local Notation before := (at_return (register rs saved) out).
  Local Notation after := (at_return rs out).
  Definition lost := candidates (sweep h before) after.

  Lemma saved_occurrence x :
    x ∈ before ↔ x ∈ after ∨ saved = Some x.
  Proof.
    destruct saved as [e|],out; rewrite /at_return /= /with_indicator
      /register /= !gmultiset_elem_of_disj_union
      !gmultiset_elem_of_singleton; naive_solver.
  Qed.

  Lemma retained x : x ∈ after -> x ∈ before.
  Proof. intros Hx. apply saved_occurrence. by left. Qed.

  (* Retirement depends on reachability through every surviving root.
     Even a distinct pending error may keep the old instance alive. *)
  Theorem last_saved e d :
    heap_closed h -> rooted h before -> saved = Some e -> object_at h e d ->
    (lost !! e = Some d ↔ ¬ reaches h after e).
  Proof.
    intros Hclosed Hroots Hsaved He.
    have Hpath : reaches h before e by apply ReachRoot,saved_occurrence; right.
    rewrite /lost (RootRelease.difference h before after Hclosed Hroots retained).
    tauto.
  Qed.

  Theorem protected :
    heap_closed h -> rooted h before ->
    (∀ e,saved = Some e -> reaches h after e) -> lost = ∅.
  Proof.
    intros Hclosed Hroots Hpath. apply (RootRelease.no_losses h before after
      Hclosed Hroots retained).
    intros x Hx. apply saved_occurrence in Hx as [Hx|Hx].
    - by apply ReachRoot.
    - by apply Hpath.
  Qed.

  Context {S : Type} `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable s : S.
  Variable release : Id -> option Id -> S -> S.
  Local Notation facts g := (group_facts γ (records g)).
  Local Notation reply g := (RegisteredRetry.returned γ g η rs saved out s).
  Local Notation mid := (sweep h before).
  Local Notation remaining := (sweep h after).
  Local Notation closed := (close_saved release saved out s).

  Definition active :=
    (⌜heap_closed h ∧ rooted h before⌝ ∗ facts mid ∗ reply mid ∗
      retired_facts γ (candidates h before))%I.

  Definition kept :=
    (facts remaining ∗ RegisteredResult.returned γ remaining η rs out closed ∗
      retired_facts γ (candidates h after))%I.

  Theorem sweep_both : facts h -∗ reply h ==∗ active.
  Proof.
    iIntros "Hfacts [Hsaved Hr]".
    iAssert ⌜heap_closed h ∧ rooted h before⌝%I as %Hvalid.
    { iDestruct "Hr" as "[_ [Hs _]]". by iApply (trace_valid with "Hs"). }
    iMod (sweep_returned γ η h s (register rs saved) out with "Hfacts Hr")
      as "(Hfacts & Hr & Hd)".
    iModIntro. iSplit; first done. by iFrame.
  Qed.

  (* Either collect just after closing the saved reference, or collect
     both before and after. Both orders deliver the same surviving heap,
     exact ledger and retirement facts. The latter also identifies the
     records retired specifically by releasing the saved occurrence. *)
  Theorem close_first : facts h -∗ reply h ==∗ kept.
  Proof.
    iIntros "Hfacts Hr".
    iMod (release_saved γ h η release with "Hr") as "Hr".
    by iApply (sweep_returned γ η h closed rs out with "Hfacts Hr").
  Qed.

  Theorem sweep_first : active ==∗ kept ∗ retired_facts γ lost.
  Proof.
    iIntros "(%Hvalid & Hfacts & Hr & Hfirst)". destruct Hvalid as [Hclosed Hroots].
    iMod (release_saved γ mid η release with "Hr") as "[Hout Hw]".
    iMod (collect_again γ η h before (register rs (issued Some out)) (pending out)
      closed Hclosed Hroots retained with "Hfirst Hfacts Hw") as "[(Hfacts & Hw & Hd) $]".
    iModIntro. by iFrame.
  Qed.

  (* Keep a successful result, when present, while observing the class
     of the exception still pending after the saved reference closed. *)
  Definition inspection :=
    (success_refs (root γ) out ∗
      run (RegisteredProbe.entry (S:=S) γ η) tt (λ cls,
        ⌜cls = option_map (pending_class h) (pending out)⌝ ∗
        observed γ η h (register rs (issued Some out)) (pending out) closed))%I.

  Theorem inspect_kept : kept -∗ inspection.
  Proof.
    iIntros "(Hfacts & [Hout Hw] & Hd)". iFrame "Hout".
    iApply (RootRelease.inspect γ η h _ _ _). by iFrame.
  Qed.

  Theorem inspect_saved : active ==∗ inspection ∗ retired_facts γ lost.
  Proof.
    iIntros "H". iMod (sweep_first with "H") as "[H $]".
    iModIntro. by iApply (inspect_kept with "H").
  Qed.

  Theorem realize_inspection : inspection ==∗ kept.
  Proof.
    iIntros "[Hout H]".
    iMod (RegisteredProbe.realize (S:=S) γ η tt _ with "H")
      as (cls) "(%Hcls & Hfacts & Hw & Hd)".
    iModIntro. by iFrame.
  Qed.
End Saved.

Lemma same_pending `{Countable Id} (h : object_heap Id) rs e :
  heap_closed h -> rooted h (at_return (register rs (Some e)) (Raised e)) ->
  lost rs (Some e) (Raised e) h = ∅.
Proof.
  intros Hclosed Hroots. apply protected; first done. done.
  intros x [= <-]. apply ReachRoot. change (e ∈ rs ⊎ {[+ e +]}).
  rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. by right.
Qed.
