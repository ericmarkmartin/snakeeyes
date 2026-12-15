From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram ArrayDrain ArrayProgram.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership OperatorPhase
  GraphTransition Realization RootExchange BoundedLoop ArrayDrain.
From SnakeEyes.Iris Require Import ArrayProgram.

(* A logical implementation can derive a fresh budget from the input
   and world at each call. The proof of a decreasing rank is separate
   from the user-provided estimate used by the storage allocator. *)
Section Measured.
  Context `{Countable Id, !objectsG Σ Id} {W A B : Type}
    `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable kept : W -> list Id.
  Variable budget : A -> W -> nat.
  Variable body : nat -> binding Σ A B.
  Local Notation runtime := (account γ pool η kept).

  Definition read_bound :=
    exchange γ pool η kept (λ a w err, (budget a w,w,err)) (λ _, []) (λ _, []).

  Definition measured : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, run read_bound a (λ limit, run (body limit) a Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read_bound with "H"). iIntros (n) "H".
    by iApply (run_wand (body n) with "H Hk").
  Defined.

  Lemma choose a w err Φ :
    runtime w err -∗ (runtime w err -∗ run (body (budget a w)) a Φ) -∗ run measured a Φ.
  Proof.
    iIntros "Hw Hk". iExists w,err. iFrame.
    iSplit; first by rewrite RootExchange.none. iIntros "Hw _". by iApply "Hk".
  Qed.

  Lemma realize_measured :
    (∀ x, live pool x) -> (∀ n, realizable (body n)) -> realizable measured.
  Proof.
    iIntros (Hlive Hbody a Φ) "H".
    have Hread : realizable read_bound by apply realize_exchange.
    iMod (Hread a _ with "H") as (n) "H". by iApply (Hbody n).
  Qed.
End Measured.

Section Worker.
  Context `{Countable Id, !objectsG Σ Id} {W M N C A : Type}
    `{!ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable kept : W -> list Id.
  Variable p : array_program W Id M N C A Id.
  Variable partial : C -> list Id.
  Variable result : A -> list Id.
  Variable fallback : api_result A Id.
  Variable budget : Id * M * N -> W -> nat.
  Local Notation hold := (root γ).
  Local Notation runtime := (account γ pool η kept).
  Local Notation family := (worker γ pool η kept p partial result fallback).
  Local Notation m := (ArrayProgram.model p).
  Local Notation owns := (λ x, roots γ (result x)).

  Definition entry := measured γ pool η kept budget family.

  Lemma realize_entry : (∀ x, live pool x) -> realizable entry.
  Proof.
    intros Hlive. apply realize_measured; first exact Hlive. intros n.
    exact (realize γ pool η kept p partial result fallback n Hlive).
  Qed.

  Variable admitted : nat -> Id -> M -> N -> W -> Prop.
  Variable rank : Id * M * C -> W -> nat.

  Lemma implementation (valid : Id -> M -> N -> W -> Prop) carried :
    (forall n, advancing m (admitted n) (decreases rank)) ->
    (forall n, below m (admitted n) rank n) ->
    (forall it token n w, valid it token n w -> admitted (budget (it,token,n) w) it token n w) ->
    ⊢ builder_spec m runtime hold valid carried owns entry.
  Proof.
    intros Hprogress Hlimit Henter.
    iIntros "!>" (it token n w Hvalid) "HP Hit Hw".
    set k := budget (it,token,n) w.
    iPoseProof (worker_ok γ pool η kept p partial result (admitted k) carried
      fallback rank k (Hprogress k) (Hlimit k)) as "#Hworker".
    iApply (choose γ pool η kept budget family (it,token,n) w None with "Hw").
    iIntros "Hw". iApply ("Hworker" with "[] HP Hit Hw").
    iPureIntro. exact (Henter _ _ _ _ Hvalid).
  Qed.
End Worker.
