From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Ownership Loan
  Realization GraphTransition CountedTransition.

(* Reply to a call with an exact multiset of outstanding occurrences.
   The input ledger can include an extra reference captured just before
   the call. A successful object reply adds a separate occurrence. *)
Section Replies.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {S A B : Type} `{!ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation W := (world S Id).
  Local Notation owned := (accepted_ref (root γ)).
  Local Notation state := (counted γ pool η).

  Definition registered (w : W) err := state w.1 w.2 err.

  Variable item : B -> option Id.
  Variable read : A -> S -> api_result B Id * S.
  Definition ready := ∀ a s, available pool (target item (read a s).1).

  Definition reply_action a s (_ : option Id) :=
    let r := read a s in (r.1, r.2, pending r.1).

  Definition answer := counted_step γ pool η reply_action (λ _,None) (issued item).

  Lemma realize_answer : realizable answer.
  Proof. apply realize_counted. Qed.

  Theorem run_answer save a (w : W) :
    available pool (target item (read a w.1).1) ->
    state w.1 (register w.2 (save a)) None -∗
    run_effect registered answer a (observe item read save a) w
      (λ out _, success_refs (λ x, owned (item x)) out).
  Proof.
    iIntros (Hsafe) "Hw".
    iApply (run_counted γ pool η reply_action (λ _,None) (issued item) a w.1
      (register w.2 (save a)) None _ with "Hw []").
    - change (available pool (pending (read a w.1).1)). by destruct (read a w.1).1.
    - change (available pool (issued item (read a w.1).1)). by destruct (read a w.1).1.
    - done.
    - iIntros "Hw Hx". iExists (reply item read save a w).2.
      iSplit; first by iPureIntro.
      iSplitL "Hx".
      + rewrite /reply_action /=. by destruct (read a w.1).1.
      + iExact "Hw".
  Qed.

  Lemma implement_reply (borrow : A -> iProp Σ) :
    ready -> ⊢ loan_operation registered borrow (λ x, owned (item x))
      (observe item read (λ _,None)) answer.
  Proof.
    intros Hsafe. iIntros "!>" (a w) "Ha Hw".
    iApply (run_effect_frame with "Ha").
    by iApply (run_answer (λ _,None) _ _ (Hsafe a w.1) with "Hw").
  Qed.
End Replies.
