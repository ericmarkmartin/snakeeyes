From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ContextEdge CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase CountedGraph
  CountedTransition RegisteredContext RegisteredRoots Realization.
Require SnakeEyes.Iris.RegisteredTake SnakeEyes.Iris.RegisteredPut.

Section Release.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable get : W -> option Id.
  Local Notation state := (storage γ η site get).
  Local Notation held := (accepted_ref (root γ)).

  (* A bookkeeping step may give up one ordinary occurrence and
     change the trace. Heap-changing operations need an exchange. *)
  Lemma update w t rs err item :
    get t = get w -> held item -∗ state w (register rs item) err ==∗ state t rs err.
  Proof.
    iIntros (Ht) "Hx [(Hs & Hv & He) Hd]".
    iMod (drop_exact _ _ with "Hs Hx") as "Hs".
    iEval (rewrite register_indicator remove_indicator) in "Hs".
    iMod (ghost_var_update (t,err) with "Hv") as "Hv".
    rewrite /storage /RegisteredReply.registered /= Ht. by iFrame.
  Qed.

  Section Action.
    Context {A : Type}.
    Variable take : A -> option Id.
    Variable step : A -> option Id -> W -> W.

    Definition action : binding Σ A unit.
    Proof.
      refine {| run := λ a Φ,(∃ w rs err,⌜get (step a err w) = get w⌝ ∗ held (take a) ∗
        state w (register rs (take a)) err ∗ (state (step a err w) rs err -∗ Φ tt))%I |}.
      iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs err) "(%He & Hx & Hw & H)".
      iExists w,rs,err. iFrame. iSplit; first done.
      iIntros "Hw". by iApply ("Hk" with "(H Hw)").
    Defined.

    Lemma run_action a w rs err :
      get (step a err w) = get w -> held (take a) -∗ state w (register rs (take a)) err -∗
      run action a (λ _,state (step a err w) rs err).
    Proof. iIntros (He) "Hx Hw". iExists w,rs,err. iFrame. iSplit; first done. by iIntros "$". Qed.

    Lemma realize_action : realizable action.
    Proof.
      iIntros (a Φ) "H". iDestruct "H" as (w rs err) "(%He & Hx & Hw & H)".
      iMod (update _ _ _ _ _ He with "Hx Hw") as "Hw".
      iModIntro. iExists tt. by iApply "H".
    Qed.
  End Action.

  (* slot_tp_finalize saves and clears the indicator before invoking
     __del__, then puts it back. The body may alter the context slot,
     so the two transfers need not use the same heap. A callback that
     raises must handle the error before this restoration can run. *)
  Section Saved.
    Context {A B : Type}.
    Variable body : binding Σ A B.

    Definition protected : binding Σ A B.
    Proof.
      refine {| run := λ a Φ,(∃ w rs err, state w rs err ∗
        (held err -∗ state w (register rs err) None -∗
         run body a (λ b, ∃ t rt, held err ∗ state t (register rt err) None ∗
           (state t rt err -∗ Φ b))))%I |}.
      iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs err) "[Hw H]".
      iExists w,rs,err. iFrame. iIntros "He Hw".
      iApply (run_wand body with "(H He Hw)"). iIntros (b) "H".
      iDestruct "H" as (t rt) "(He & Ht & H)". iExists t,rt. iFrame.
      iIntros "Ht". by iApply ("Hk" with "(H Ht)").
    Defined.

    Lemma realize_protected : realizable body -> realizable protected.
    Proof.
      iIntros (Hbody a Φ) "H". iDestruct "H" as (w rs err) "[[Hw Hd] H]".
      iMod (RegisteredTake.transfer γ _ η w rs err with "Hw") as "[He Hw]".
      iMod (Hbody a _ with "(H He [Hw Hd])") as (b) "H"; first by iFrame.
      iDestruct "H" as (t rt) "(He & [Ht Hd] & H)".
      iMod (RegisteredPut.transfer γ _ η t rt None err with "Ht He") as "[_ Ht]".
      iModIntro. iExists b. iApply "H". by iFrame.
    Qed.

    Lemma run_protected a w rs err t rt :
      state w rs err -∗
      (state w (register rs err) None -∗
       run body a (λ _,state t (register rt err) None)) -∗
      run protected a (λ _,state t rt err).
    Proof.
      iIntros "Hw Hbody". iExists w,rs,err. iFrame. iIntros "He Hw".
      iApply (run_wand body with "(Hbody Hw)"). iIntros (b) "Ht". iExists t,rt. iFrame. by iIntros "$".
    Qed.
  End Saved.
End Release.
