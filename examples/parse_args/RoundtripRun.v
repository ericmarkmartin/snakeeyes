From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction SequenceStorage
  BuilderProfile Packing TupleView BuildValue ObjectBuild ParseArgs ArgumentChoice BuildParse.
From SnakeEyes.Iris Require Import ArgumentList Ownership RootList BuilderState BuilderExample
  PackState CursorState Methods ObjectReserve BuildParse BuildParseRun.
From SnakeEyes.Examples.BuildValue Require Execution.

Section Runs.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_varG Σ (option nat), !ghost_varG Σ (cursor_cell nat)}.
  Local Notation runtime γ η ρ empty := (shared small_budget γ η ρ empty 3 4 4).
  Local Notation run γ η ρ empty := (execute small_budget γ η ρ empty 3 4 4).
  Local Notation view empty := (outcome small_budget empty 3 4 4).
  Local Notation slot empty := (local_after small_budget empty 3 4 4).

  (* The demonstration heap deliberately aliases its error reserves.
     Give the parser a separate root to that same object. *)
  Lemma setup :
    ⊢ |==> ∃ γ η ρ empty w x,
      runtime γ η ρ empty w None ∗ root γ x ∗ root γ 3.
  Proof.
    iMod Execution.start as (γ η ρ empty w x) "([ [Hw Hcache] Hr] & Hx & Ha)".
    iDestruct (error_reserve_live small_budget γ η ρ w None 4 with "Hw") as %Hlive;
      first by left.
    iDestruct "Hw" as (rs) "((%Hc & Hs & Hmap) & Hother)".
    iMod (root_acquire _ _ _ _ Hlive with "Hs") as "[Hs Htyp]".
    iAssert (builder_runtime small_budget γ η ρ w None) with "[Hs Hmap Hother]" as "Hw".
    { iExists (rs ⊎ {[+ 4 +]}). iFrame "Hother Hs Hmap". done. }
    iModIntro. iExists γ, η, ρ, empty, w, x. by iFrame "Hw Hcache Hr Htyp Hx Ha".
  Qed.

  (* No slots are allocated for (). The parser's optional fallback
     pins the cached tuple before the temporary reference is dropped. *)
  Lemma return_cached :
    ⊢ |==> ∃ γ η ρ p empty w x,
      runtime γ η ρ empty w None ∗ root γ x ∗ root γ 3 ∗ root γ empty ∗
      handle p (Some empty).
  Proof.
    iMod setup as (γ η ρ empty w x) "(Hw & Hx & Ha)".
    iDestruct (cache_view with "Hw") as %Hempty.
    iMod (new_cell (inr (Some x))) as (p) "Hp".
    iMod (run γ η ρ empty true ExplicitTuple [] [] w [40;41]%Z [124;79]%Z p (Some x)
      eq_refl (covers_self _) (or_introl eq_refl) with "[] [] Hp Hw")
      as "(_ & _ & _ & Hp & Hw & Hout)"; [by rewrite /list_roots /=|by rewrite /list_roots /=|].
    have Hresult : view empty true ExplicitTuple [] w = Returned empty.
    { change (answer 4 4 true empty (sequence_heap w) = Returned empty).
      by rewrite /answer /decision Hempty. }
    have Hword : slot empty true ExplicitTuple [] w (Some x) = Some empty.
    { change (result_word 4 4 true empty (sequence_heap w) (Some x) = Some empty).
      by rewrite /result_word /answer /decision Hempty. }
    iEval (rewrite Hresult) in "Hout". iEval (rewrite Hresult) in "Hw".
    iEval (rewrite Hword) in "Hp".
    iModIntro. iExists γ, η, ρ, p, empty, w, x. iSplitL "Hw"; first done.
    iFrame "Hx Ha Hp". done.
  Qed.

  (* Repeated O reads need one loan. The third argument transfers
     a different root. A failed allocation leaves the cell untouched
     even though a successful build would initialize the optional slot. *)
  Lemma skip_local (old : option nat) :
    ⊢ |==> ∃ γ η ρ p empty w x,
      runtime γ η ρ empty w (Some 4) ∗ root γ x ∗ handle p old.
  Proof.
    iMod setup as (γ η ρ empty w x) "(Hw & Hx & Ha)".
    iMod (new_cell (inr old)) as (p) "Hp".
    iMod (run γ η ρ empty true Automatic [(Retain,x);(Retain,x);(Transfer,3)] [x] w
      [79;79;78]%Z [124;79]%Z p old eq_refl (covers_twice _) (or_introl eq_refl)
      with "[Hx] [Ha] Hp Hw") as "(_ & _ & [Hx _] & Hp & Hw & _)".
    - rewrite /list_roots /=. by iFrame.
    - rewrite /list_roots /=. by iFrame.
    - iModIntro. iExists γ, η, ρ, p, empty, w, x. iFrame "Hx".
      by iSplitL "Hw".
  Qed.

  (* (S) and a mandatory O first acquire two independent references
     to the original identity. Bare NN takes those exact references.
     It builds a pair, so the next one-item parse fails with its old
     cell untouched. The cell alone confers no right to use x. *)
  Theorem transfer_twice :
    ⊢ |==> ∃ γ η ρ p empty w x t,
      runtime γ η ρ empty w (Some 4) ∗ root γ 3 ∗ handle p (Some x) ∗
      ⌜read_tuple (sequence_heap w) t = Some [x;x]⌝.
  Proof.
    iMod setup as (γ η ρ empty w x) "(Hw & Hx & Ha)".
    iMod (new_cell (inr (None : option nat))) as (p) "Hp".
    iMod (run γ η ρ empty false ExplicitTuple [(Retain,x)] [x] w
      [40;83;41]%Z [79]%Z p None eq_refl (covers_self _) (or_introl eq_refl)
      with "[Hx] [] Hp Hw") as "(_ & _ & [Hx _] & Hp & Hw & Hnew)".
    { rewrite /list_roots /=. by iFrame. }
    { by rewrite /list_roots /=. }
    set mid := assembled small_budget [x] w.
    have Hok : answer 4 4 false (fresh_sequence w) (sequence_heap mid) = Returned x.
    { by rewrite /answer /decision /mid installed. }
    have Hresult : view empty false ExplicitTuple [(Retain,x)] w = Returned x by exact Hok.
    have Hword : slot empty false ExplicitTuple [(Retain,x)] w None = Some x.
    { change (result_word 4 4 false (fresh_sequence w) (sequence_heap mid) None = Some x).
      by rewrite /result_word Hok. }
    iEval (rewrite Hresult) in "Hnew". iEval (rewrite Hresult) in "Hw".
    iEval (rewrite Hword) in "Hp".
    iMod (run γ η ρ empty false Automatic [(Transfer,x);(Transfer,x)] [] mid
      [78;78]%Z [79]%Z p (Some x) eq_refl (covers_self _) (or_introl eq_refl)
      with "[] [Hx Hnew] Hp Hw") as "(_ & _ & _ & Hp & Hw & _)".
    { by rewrite /list_roots /=. }
    { rewrite /list_roots /=. by iFrame "Hx Hnew". }
    set after := assembled small_budget [x;x] mid.
    have Hbad : answer 4 4 false (fresh_sequence mid) (sequence_heap after) = Raised 4.
    { by rewrite /answer /decision /after installed. }
    have He : view empty false Automatic [(Transfer,x);(Transfer,x)] mid = Raised 4 by exact Hbad.
    have Hold : slot empty false Automatic [(Transfer,x);(Transfer,x)] mid (Some x) = Some x.
    { change (result_word 4 4 false (fresh_sequence mid) (sequence_heap after) (Some x) = Some x).
      by rewrite /result_word Hbad. }
    iEval (rewrite He) in "Hw". iEval (rewrite Hold) in "Hp".
    iModIntro. iExists γ, η, ρ, p, empty, after, x, (fresh_sequence mid).
    iSplitL "Hw"; first done. iFrame "Ha Hp". iPureIntro. apply installed.
  Qed.
End Runs.
