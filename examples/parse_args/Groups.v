From Stdlib Require Import ZArith.
From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result BuilderProfile SequenceStorage
  BuildValue GroupLifetime.
From SnakeEyes.Iris Require Import Ownership ArgumentList RootList BuilderExample
  CursorState CountedGraph GroupState GroupBuilder GroupLifetime.
From SnakeEyes.Examples.ParseArgs Require Import RoundtripRun.

Section Runs.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_varG Σ (option nat), !ghost_varG Σ (cursor_cell nat)}.
  Local Notation state γ η ρ empty := (precise small_budget γ η ρ empty 3 4 4).
  Local Notation run γ η ρ empty := (run_group small_budget γ η ρ empty 3 4 4).
  Local Notation fresh := fresh_sequence.
  Implicit Types (w : sequence_world nat) (rs : gmultiset nat) (x : nat).

  Lemma return_transfer γ η ρ empty w rs x p old :
    state γ η ρ empty w rs None -∗ root γ x -∗ handle p old ==∗
    state γ η ρ empty (released w) rs None ∗ retired γ (fresh w) ∗
    handle p (Some x) ∗ root γ x.
  Proof.
    iIntros "Hw Hx Hp".
    iAssert (⌜x ∈ rs⌝)%I as %Hx.
    { iEval (rewrite storage) in "Hw". iDestruct "Hw" as "[(_ & Hs & _) _]".
      by iApply (root_present with "Hs Hx"). }
    iMod (run γ η ρ empty false w rs [(Transfer,x)] [] [79]%Z p old
      ltac:(done) (covers_self _) (or_introl eq_refl) with "Hw [] [Hx] Hp")
      as "(_ & _ & Hw & Hd & Hp & _ & Hy)".
    { by rewrite /list_roots /=. }
    { rewrite /list_roots /=. by iFrame. }
    have Hcount : with_return Some (debited rs [(Transfer,x)]) (verdict small_budget 4 [x]) = rs.
    { change ((rs ∖ list_to_set_disj [x]) ⊎ {[+ x +]} = rs).
      rewrite list_to_set_disj_cons list_to_set_disj_nil. multiset_solver. }
    iEval (rewrite Hcount) in "Hw".
    iModIntro. iSplitL "Hw"; first done. iSplitL "Hd"; first done. by iSplitL "Hp".
  Qed.

  (* Use N twice, each time consuming the root returned by the last
     promotion. Neither temporary remains in the payload map and the
     second allocation must choose a different logical identity. *)
  Theorem distinct_temporaries :
    ⊢ |==> ∃ γ η ρ empty w rs p x,
      state γ η ρ empty (released (released w)) rs None ∗ root γ 3 ∗ root γ x ∗
      handle p (Some x) ∗ retired γ (fresh w) ∗ retired γ (fresh (released w)) ∗
      ⌜fresh (released w) ≠ fresh w⌝.
  Proof.
    iMod setup as (γ η ρ empty w x) "(Hw & Hx & Ha)".
    iDestruct (reveal with "Hw") as (rs) "Hw".
    iMod (new_cell (inr (None : option nat))) as (p) "Hp".
    iMod (return_transfer with "Hw Hx Hp") as "(Hw & Hd & Hp & Hx)".
    iMod (return_transfer with "Hw Hx Hp") as "(Hw & He & Hp & Hx)".
    iModIntro. iExists γ, η, ρ, empty, w, rs, p, x.
    iFrame "Hw Ha Hx Hp Hd He". iPureIntro. apply new_id.
  Qed.

  (* The second parse starts by storing the temporary as the optional
     fallback. It rejects the pair. The stale word therefore names a
     retired identity, even as the indicator keeps its own live root. *)
  Lemma rejected_pair γ η ρ empty w rs x p old :
    state γ η ρ empty w rs None -∗ root γ x -∗ handle p old ==∗
      state γ η ρ empty (released (released w)) (rs ∖ {[+ x +]}) (Some 4) ∗
      retired γ (fresh w) ∗ retired γ (fresh (released w)) ∗
      handle p (Some (fresh (released w))).
  Proof.
    iIntros "Hw Hx Hp".
    iMod (run γ η ρ empty false w rs [(Retain,x)] [x] [79]%Z p old
      ltac:(done) (covers_self _) (or_introl eq_refl) with "Hw [Hx] [] Hp")
      as "(_ & _ & Hw & Hd & Hp & [Hx _] & Hy)".
    { rewrite /list_roots /=. by iFrame. }
    { by rewrite /list_roots /=. }
    have Hcount : with_return Some (debited rs [(Retain,x)]) (verdict small_budget 4 [x]) =
        rs ⊎ {[+ x +]}.
    { change ((rs ∖ list_to_set_disj ([] : list nat)) ⊎ {[+ x +]} = rs ⊎ {[+ x +]}).
      rewrite list_to_set_disj_nil. multiset_solver. }
    iEval (rewrite Hcount) in "Hw".
    iMod (run γ η ρ empty true (released w) (rs ⊎ {[+ x +]}) [(Transfer,x);(Transfer,x)]
      [] [124;79]%Z p (Some x) ltac:(done) (covers_self _) (or_introl eq_refl)
      with "Hw [] [Hx Hy] Hp") as "(_ & _ & Hw & He & Hp & _)".
    { by rewrite /list_roots /=. }
    { rewrite /list_roots /=. by iFrame "Hx Hy". }
    have Hfinal : with_return Some (debited (rs ⊎ {[+ x +]}) [(Transfer,x);(Transfer,x)])
        (verdict small_budget 4 [x;x]) = rs ∖ {[+ x +]}.
    { change ((rs ⊎ {[+ x +]}) ∖ list_to_set_disj [x;x] = rs ∖ {[+ x +]}).
      rewrite !list_to_set_disj_cons list_to_set_disj_nil. multiset_solver. }
    iEval (rewrite Hfinal) in "Hw".
    iModIntro. iSplitL "Hw"; first done. iSplitL "Hd"; first done. by iSplitL "He".
  Qed.

  (* The transfer and the exception refer to the same identity. The
     transfer counts once and the newly installed indicator once. *)
  Lemma failed_allocation γ η ρ empty w rs x p old :
    state γ η ρ empty w rs None -∗ root γ x -∗ handle p old ==∗
      state γ η ρ empty w rs (Some 4) ∗ root γ x ∗ handle p old.
  Proof.
    iIntros "Hw Hx Hp".
    iDestruct (facts with "Hw") as %(_ & _ & _ & _ & _ & Hfault).
    iAssert (|==> state γ η ρ empty w (rs ⊎ {[+ 4 +]}) None ∗ root γ 4)%I
      with "[Hw]" as "H".
    { iEval (rewrite storage) in "Hw". rewrite storage.
      iDestruct "Hw" as "[(%Hc & Hs & Hm) Hr]".
      iMod (root_acquire γ _ rs 4 Hfault with "Hs") as "[Hs Hnext]".
      iModIntro. iSplitR "Hnext"; last done.
      iSplitR "Hr"; last done. iSplit; first done. by iSplitL "Hs". }
    iMod "H" as "[Hw Hmove]".
    set args := [(Retain,x);(Retain,x);(Transfer,4)].
    iMod (run γ η ρ empty true w (rs ⊎ {[+ 4 +]}) args [x] [124;79]%Z p old
      ltac:(done) (covers_twice _) (or_introl eq_refl) with "Hw [Hx] [Hmove] Hp")
      as "(_ & _ & Hw & _ & Hp & [Hx _] & _)".
    { rewrite /args /list_roots /=. by iFrame. }
    { rewrite /args /list_roots /=. by iFrame. }
    have Hcount : with_return Some (debited (rs ⊎ {[+ 4 +]}) args)
        (verdict small_budget 4 args.*2) = rs.
    { change ((rs ⊎ {[+ 4 +]}) ∖ list_to_set_disj [4] = rs).
      rewrite list_to_set_disj_cons list_to_set_disj_nil. multiset_solver. }
    iEval (rewrite Hcount) in "Hw".
    iModIntro. iSplitL "Hw"; first done. by iSplitL "Hx".
  Qed.
End Runs.
