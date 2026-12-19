From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Reference
  CountedGraph CountedTransition RegisteredRoots RegisteredTake PrivateReply
  Loan Argument Realization RealizeHint RealizePublication.

(* PyErr_SetRaisedException transfers the argument into the indicator
   before releasing the previous exception. The exchange alone neither
   allocates nor drops a root, even with two occurrences of the same id. *)
Section Put.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable h : object_heap Id.
  Variable η : gname.
  Local Notation held := (accepted_ref (root γ)).
  Local Notation state := (counted γ h η).
  Local Notation current := (private_roots γ h η).

  Lemma transfer s rs old new :
    state s (register rs new) old -∗ held new ==∗
    held old ∗ state s (register rs old) new.
  Proof.
    iIntros "(Hs & Hv & $) Hnew".
    iMod (ghost_var_update (s,new) with "Hv") as "$". iFrame.
    have Heq : with_indicator (register rs new) old = with_indicator (register rs old) new.
    { destruct new,old; simpl; multiset_solver. }
    by rewrite Heq.
  Qed.

  Definition exchange : binding Σ (option Id) (option Id).
  Proof.
    refine {| run := λ new Φ,(∃ s rs old, state s (register rs new) old ∗ held new ∗
      (held old -∗ state s (register rs old) new -∗ Φ old))%I |}.
    iIntros (new Φ Ψ) "H Hk". iDestruct "H" as (s rs old) "(Hw & Hx & H)".
    iExists s,rs,old. iFrame. iIntros "Hx Hw". by iApply ("Hk" with "(H Hx Hw)").
  Defined.

  Lemma run_exchange s rs old new :
    state s (register rs new) old -∗ held new -∗ run exchange new
      (λ v,⌜v = old⌝ ∗ held v ∗ state s (register rs v) new)%I.
  Proof.
    iIntros "Hw Hx". iExists s,rs,old. iFrame. iIntros "Hx Hw". by iFrame.
  Qed.

  Lemma realize_exchange : realizable exchange.
  Proof.
    iIntros (new Φ) "H". iDestruct "H" as (s rs old) "(Hw & Hx & H)".
    iMod (transfer with "Hw Hx") as "[Hx Hw]". iModIntro. iExists old.
    by iApply ("H" with "Hx Hw").
  Qed.

  Variable drop : binding Σ Id unit.
  Definition put := loan_binding exchange (optional_binding drop identity_binding).

  Lemma realize : realizable drop -> realizable put.
  Proof.
    intros Hdrop. apply realize_loan; first apply realize_exchange.
    by apply realize_optional_binding; last apply realize_identity.
  Qed.

  (* A callback returning with a clear indicator can restore its saved
     exception without invoking the release binding. *)
  Lemma restore s rs err :
    state s (register rs err) None -∗ held err -∗
    run put err (λ _,state s rs err).
  Proof.
    iIntros "Hw Hx". iPoseProof (run_exchange with "Hw Hx") as "H".
    iApply (run_wand exchange with "H").
    by iIntros (v) "(-> & _ & Hw)".
  Qed.

  Variable release : option Id -> Id -> S -> S -> Prop.
  Definition releases :=
    (□ ∀ s rs err x, root γ x -∗ state s (register rs (Some x)) err -∗
      run drop x (λ _,∃ t,⌜release err x s t⌝ ∗ state t rs err))%I.

  Lemma run_put s rs old new :
    releases -∗ state s (register rs new) old -∗ held new -∗
    run put new (λ _,∃ t,⌜clear_effect (release new) old s t⌝ ∗ state t rs new)%I.
  Proof.
    iIntros "#Hdrop Hw Hx". iPoseProof (run_exchange with "Hw Hx") as "H".
    iApply (run_wand exchange with "H").
    iIntros (v) "(-> & Hx & Hw)". destruct old as [x|].
    - by iApply ("Hdrop" $! s rs new x with "Hx Hw").
    - iExists s. by iFrame.
  Qed.

  Theorem implement :
    releases -∗ replace_spec current (reference γ) release put.
  Proof.
    iIntros "#Hdrop !>" (s old new v) "[-> Hx] H". iDestruct "H" as (rs) "Hw".
    iDestruct (registered_extra γ h η s rs old new with "Hw Hx") as %Heq.
    remember (without_root rs new) as base eqn:Hbase. clear Hbase. subst rs.
    iPoseProof (run_put with "Hdrop Hw Hx") as "H".
    iApply (run_wand put with "H"). iIntros (_) "H".
    iDestruct "H" as (t Hrel) "Hw". iExists t. iSplit; first done. by iExists base.
  Qed.
End Put.
