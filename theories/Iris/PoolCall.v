From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase GraphBootstrap
  GraphTransition Realization.

(* A fixed graph reserves the identities used by a script. Arbitrary
   caller roots survive each call. The pending exception, the result
   and an explicitly released root are tracked separately. *)
Section Pool.
  Context `{Countable Id, !objectsG Σ Id} {W : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation runtime := (state (W:=W) γ pool η).
  Local Notation owned := (accepted_ref (root γ)).

  Lemma start_pool w rs :
    heap_closed pool -> (∀ x, x ∈ rs -> live pool x) ->
    ⊢ |==> ∃ γ η, state (W:=W) γ pool η w None ∗ [∗ mset] x ∈ rs, root γ x.
  Proof.
    iIntros (Hclosed Hlive).
    iMod (bootstrap_graph pool rs Hclosed Hlive) as (names) "([Hs _] & _ & Hrs)".
    iMod (ghost_var_alloc (w,None : option Id)) as (cell) "Hv".
    iModIntro. iExists names,cell. iFrame "Hrs". iExists _. by iFrame.
  Qed.

  Section Call.
    Context {A B : Type}.
    Local Notation result := (api_result B Id).
    Variable fn : A -> W -> result * W.
    Variable give : B -> option Id.

    Definition returned (answer : result) :=
      match answer with Returned x => give x | Raised _ => None end.

    Definition invoke : binding Σ A result :=
      transition γ pool η (λ a w _, (fn a w, pending (fn a w).1)) (λ _, None) returned.

    Lemma run_invoke a w Φ :
      available pool (pending (fn a w).1) -> available pool (returned (fn a w).1) ->
      runtime w None -∗
      (runtime (fn a w).2 (pending (fn a w).1) -∗ owned (returned (fn a w).1) -∗ Φ (fn a w).1) -∗
      run invoke a Φ.
    Proof. iIntros (He Hr) "Hw Hk". iExists w,None. by iFrame. Qed.

    Lemma invoke_total a w Φ :
      (∀ x, live pool x) ->
      runtime w None -∗
      (runtime (fn a w).2 (pending (fn a w).1) -∗ owned (returned (fn a w).1) -∗ Φ (fn a w).1) -∗
      run invoke a Φ.
    Proof.
      intros Hlive. have Havail : ∀ x, available pool x by intros []; [apply Hlive|done].
      by apply run_invoke.
    Qed.

    Lemma realize_invoke : realizable invoke.
    Proof. apply realize_transition. Qed.
  End Call.

  Variable update : Id -> W -> W.
  Definition dismiss : binding Σ Id unit :=
    transition γ pool η (λ e w _, (tt,update e w,None)) (λ _, None) (λ _, None).
  Definition discard : binding Σ Id unit :=
    transition γ pool η (λ x w err, (tt,update x w,err)) Some (λ _, None).

  Lemma run_dismiss e w Φ :
    runtime w (Some e) -∗ (runtime (update e w) None -∗ Φ tt) -∗ run dismiss e Φ.
  Proof.
    iIntros "Hw Hk". iExists w,(Some e). iFrame. iSplit; first done.
    iIntros "Hw _". by iApply "Hk".
  Qed.

  Lemma run_discard x w Φ :
    root γ x -∗ runtime w None -∗
    (runtime (update x w) None -∗ Φ tt) -∗ run discard x Φ.
  Proof.
    iIntros "Hx Hw Hk". iExists w,None. iFrame.
    iIntros "Hw _". by iApply "Hk".
  Qed.

  Lemma realize_dismiss : realizable dismiss.
  Proof. apply realize_transition. Qed.
  Lemma realize_discard : realizable discard.
  Proof. apply realize_transition. Qed.
End Pool.
