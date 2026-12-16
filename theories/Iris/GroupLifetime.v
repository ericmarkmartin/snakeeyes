From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  BuilderProfile Packing BuildValue ObjectBuild ParseArgs ArgumentChoice GroupLifetime.
From SnakeEyes.Iris Require Import Ownership RootList Allocation ArgumentList Methods
  SequenceStorage GraphRoots CountedGraph CursorState ArgumentHold SnapshotRetirement
  GroupState GroupBuilder.

Section Retirement.
  Context `{Countable Id, !Infinite Id}.
  Variable typ : Id.
  Local Notation fresh := fresh_sequence.
  Local Notation heap := sequence_heap.

  (* Every promoted item and the error reserve were live before the
     allocation. Neither can alias the fresh temporary. *)
  Lemma unrooted_after w (rs : gmultiset Id) items :
    (∀ x, x ∈ rs -> live (heap w) x) ->
    live (heap w) typ -> items_live w items ->
    let out := selected typ items in
    fresh w ∉ with_indicator (with_return Some rs out) (pending out).
  Proof.
    intros Hroots Htyp Hitems.
    have Hfresh : ¬live (heap w) (fresh w).
    { intros [d Hd]. by rewrite /object_at fresh_sequence_absent in Hd. }
    have Hfree : fresh w ∉ rs by intros Hm; apply Hfresh, Hroots.
    have Hne : fresh w ≠ typ by intros <-.
    destruct items as [|x [|y ys]]; cbn [selected with_return with_indicator pending].
    - multiset_solver.
    - have Hx : fresh w ≠ x by intros Heq; apply Hfresh, Hitems; rewrite Heq; left.
      multiset_solver.
    - multiset_solver.
  Qed.
End Retirement.

Section Execution.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id), !ghost_varG Σ (cursor_cell Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Variable allow : bool.
  Local Notation state := (precise policy γ η ρ empty none system typ).
  Local Notation fresh := fresh_sequence.
  Local Notation heap := sequence_heap.
  Local Notation make := (assembled policy).
  Local Notation hold := (root γ).
  Local Notation roots := (list_roots γ).
  Local Notation result := (verdict policy typ).
  Local Notation header := (fresh_header (builder_effects policy) TuplePayload).
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id) (args : list (ownership * Id)).

  Lemma consume w rs args u p old :
    args ≠ [] -> matches (shape allow) u ->
    consistent w -> heap_closed (heap w) -> (∀ x, x ∈ rs -> live (heap w) x) ->
    live (heap w) typ -> items_live w args.*2 ->
    let t := fresh w in
    let out := selected typ args.*2 in
    state (make args.*2 w) (rs ⊎ {[+ t +]}) None -∗
    complete policy γ η w args -∗ hold t -∗ handle p old ==∗
      state (released w) (with_return Some rs out) (pending out) ∗
      retired γ t ∗ handle p (stored typ allow args.*2 w old) ∗ success_refs hold out.
  Proof.
    iIntros (Hne Hu Hc Hclosed Hroots Htyp Hitems t out) "[Hw Hmeta] Hd Ht Hp".
    have Hargs : args.*2 ≠ [] by destruct args.
    have Hfree : fresh w ∉ with_indicator (with_return Some rs out) (pending out).
    { by apply (unrooted_after typ w rs args.*2 Hroots Htyp Hitems). }
    have Hiso : no_incoming (heap (make args.*2 w)) t.
    { rewrite assembled_once. apply fresh_no_incoming; first done. apply fresh_sequence_absent. }
    iMod (execute_hold γ ρ system typ allow t u p old (heap (make args.*2 w)) rs Hu
      with "Ht Hp Hw") as "(_ & Hp & Hout & Hw)".
    unfold t.
    iEval (rewrite (parsed policy system typ allow args.*2 w Hargs)) in "Hw".
    iEval (rewrite (parsed policy system typ allow args.*2 w Hargs)) in "Hout".
    iEval (rewrite (parsed_word policy system typ allow args.*2 w old Hargs)) in "Hp".
    iAssert (state (make args.*2 w) (with_return Some rs out) (pending out))
      with "[Hw Hmeta]" as "Hw"; first by iFrame.
    iEval (rewrite storage) in "Hw". iDestruct "Hw" as "[Hs Hr]".
    iMod (retire_store γ η _ _ (fresh w) header (Published TuplePayload args.*2) Hfree Hiso
      with "Hs Hd") as "[Hs Hd]".
    iEval (rewrite (retire_exact _ _ _ Hc)) in "Hs".
    iModIntro. rewrite storage. iFrame "Hs Hr Hd Hp". unfold out. by destruct (selected typ args.*2).
  Qed.

  Definition retired_group w args : iProp Σ :=
    if over_budget policy args.*2 then emp%I else retired γ (fresh w).

  (* The multiset excludes the indicator. The adjusted count subtracts
     every N exactly once and adds a root only on successful promotion.
     A failed allocation never reserves or retires an identity. *)
  Theorem run_group w rs args loans u p old :
    args ≠ [] -> covers loans (inputs Retain args) -> matches (shape allow) u ->
    let mid := prediction policy empty none ExplicitTuple args w in
    let out := result args.*2 in
    let last := finish policy args.*2 w in
    state w rs None -∗ roots loans -∗ roots (inputs Transfer args) -∗ handle p old ==∗
      ⌜eager policy empty none system typ allow args w out last⌝ ∗
      ⌜used policy empty none system args w mid.1 mid.2⌝ ∗
      state last (with_return Some (debited rs args) out) (pending out) ∗
      retired_group w args ∗ handle p (local policy typ allow args.*2 w old) ∗
      roots loans ∗ success_refs hold out.
  Proof.
    iIntros (Hne Hcover Hu mid out last) "Hw Hl Hm Hp".
    iDestruct (facts with "Hw") as %(Hc & Hclosed & Hroots & _ & Htyp & _).
    iDestruct (arguments_live policy γ η ρ empty none system typ w rs args loans Hcover
      with "Hw Hl Hm") as %[Hlive _].
    have Heager : eager policy empty none system typ allow args w out last.
    { by apply eager_exact. }
    iFrame (Heager).
    unfold out, last, verdict, finish, retired_group, local.
    destruct (over_budget policy args.*2) eqn:Hsize.
    - iMod (GroupBuilder.fail policy γ η ρ empty none system typ w rs args loans
        Hne Hsize Hcover with "Hw Hl Hm") as "(%Hused & Hw & Hl)".
      destruct (proj2 Hused) as [Heq Ha].
      iModIntro. iSplit; first by iPureIntro; unfold mid; rewrite -Heq -Ha.
      iSplitL "Hw"; first done. iSplit; first done. by iFrame "Hp Hl".
    - iMod (prepare policy γ η ρ empty none system typ w rs args loans Hne Hsize Hcover
        with "Hw Hl Hm") as "(%Hused & Hw & Hd & Ht & Hl)".
      have Hkept : ∀ x, x ∈ debited rs args -> live (heap w) x.
      { intros x Hx. apply Hroots. unfold debited in Hx. multiset_solver. }
      iMod (consume w (debited rs args) args u p old Hne Hu Hc Hclosed Hkept Htyp Hlive
        with "Hw Hd Ht Hp") as "(Hw & Hd & Hp & Hout)".
      destruct (proj2 Hused) as [Heq Ha].
      iModIntro. iSplit; first by iPureIntro; unfold mid; rewrite -Heq -Ha.
      by iFrame "Hw Hd Hp Hl Hout".
  Qed.
End Execution.
