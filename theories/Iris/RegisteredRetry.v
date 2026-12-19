From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects EffectProgram CacheProgram
  CacheLedger Ledger RetryCapture.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Loan Realization
  RegisteredReply RegisteredTake RegisteredResult RetryCapture.
Require SnakeEyes.Iris.RegisteredDrop.

Section Replay.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation current := (registered γ pool η).
  Local Notation hold := (root γ).
  Local Notation take := (RegisteredTake.take (S:=S) γ pool η).
  Local Notation W := (world S Id).
  Local Notation result := (api_result Id Id).

  Theorem transfer : ⊢ take_spec current hold take move.
  Proof.
    iIntros "!>" (e [s rs]) "Hw".
    iPoseProof (run_take γ pool η s rs (Some e) with "Hw") as "H".
    iApply (run_wand take with "H"). iIntros (v) "[[$ $] Hw]".
    iExists (s,register rs (Some e)). by iFrame.
  Qed.

  (* The caller can close the two returned occurrences independently.
     A pending exception is not one of those occurrences. *)
  Definition returned rs saved r t :=
    (accepted_ref hold saved ∗ RegisteredResult.returned γ pool η
      (register rs saved) r t)%I.

  Variable release : Id -> option Id -> S -> S.

  Definition close_saved saved (out : result) (s : S) :=
    match saved with Some e => release e (pending out) s | None => s end.

  (* Consume just the reference in the output cell. If the same
     exception is pending, its independent occurrence remains live. *)
  Theorem release_saved rs saved r t :
    returned rs saved r t ==∗
    RegisteredResult.returned γ pool η rs r (close_saved saved r t).
  Proof.
    iIntros "[Hold [Hout Hw]]". destruct saved as [e|]; last by iFrame.
    set before := (t,register (register rs (Some e)) (issued Some r)).
    iPoseProof (RegisteredDrop.implement γ pool η Some release $! e (pending r) before
      with "Hold Hw") as "H".
    iMod (RegisteredDrop.realize γ pool η Some release e _ with "H") as (u) "H".
    iDestruct "H" as (w Hstep) "Hw".
    change (w = RegisteredDrop.counted Some release e (pending r) before) in Hstep.
    have Hafter : w = (close_saved (Some e) r t,register rs (issued Some r)).
    { rewrite Hstep /before /RegisteredDrop.counted /=. f_equal.
      destruct r; simpl; multiset_solver. }
    clear Hstep. subst w. iModIntro. iSplitL "Hout"; done.
  Qed.

  Theorem release_both rs saved r t :
    returned rs saved r t ==∗
    current (close_with release r (close_saved saved r t),rs) (pending r).
  Proof.
    iIntros "H". iMod (release_saved with "H") as "H".
    by iApply (release_with γ pool η release with "H").
  Qed.

  Variable borrow : A -> iProp Σ.
  Variable first : A -> effect W Id Id.
  Variable second : Id -> A -> effect W Id Id.
  Variable call : binding Σ A result.
  Variable again : Id -> binding Σ A result.
  Local Notation capture a := (retry (first a) move (λ e,second e a)).

  Theorem execute a s rs saved r t :
    realizable call -> (∀ e,realizable (again e)) ->
    (∀ old out u,capture a old (s,rs) out u ->
      old = saved ∧ out = r ∧ u = (t,register (register rs saved) (issued Some r))) ->
    loan_operation current borrow hold first call -∗
    (∀ e,loan_operation current borrow hold (second e) (again e)) -∗
    borrow a -∗ current (s,rs) None ==∗ borrow a ∗ returned rs saved r t.
  Proof.
    iIntros (Hfirst Hsecond Hexact) "Hfirst Hnext Ha Hw".
    iPoseProof (RetryCapture.implement current hold hold borrow call take again
      first move second a (s,rs) with "Hfirst [] Hnext Ha Hw") as "H"; first iApply transfer.
    iMod (RetryCapture.realize call take again Hfirst
      (RegisteredTake.realize γ pool η) Hsecond a _ with "H") as ([old out]) "H".
    iDestruct "H" as (u Hrun) "(Ha & Hsaved & Hout & Hw)".
    destruct (Hexact old out u Hrun) as [-> [-> ->]]. iModIntro. by iFrame.
  Qed.

  Theorem program a plain next f g s rs saved r t :
    tracks ∅ (issued_roots Some) plain (first a) ->
    (∀ e,tracks ∅ (issued_roots Some) (next e) (second e a)) ->
    implements plain f -> (∀ e,implements (next e) (g e)) ->
    RetryCapture.run f g s = (saved,r,t) ->
    realizable call -> (∀ e,realizable (again e)) ->
    loan_operation current borrow hold first call -∗
    (∀ e,loan_operation current borrow hold (second e) (again e)) -∗
    borrow a -∗ current (s,rs) None ==∗ borrow a ∗ returned rs saved r t.
  Proof.
    intros Hfirst Hsecond Hf Hg Hrun Hcall Hnext.
    apply (execute a s rs saved r t Hcall Hnext). intros old out u.
    apply (counted_exact plain next (first a) (λ e,second e a) Hfirst Hsecond
      f g s rs saved r t Hf Hg Hrun).
  Qed.
End Replay.
