From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph IterableScenario.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase GraphBootstrap
  GraphTransition Realization.

(* The pool reserves all callback and exception identities in advance.
   It is a closed heap, independent of the event log that records the
   script's constructor effects and set contents. *)
Definition reserved : list obj :=
  [Meta; Source; Iterator; Member; Rejected; Target; Stop; NoMemory;
   OpenError; ReadFailure; BadHash].

Definition descriptor x := ObjectRecord Meta
  (match x with Meta => ClassBases [] | _ => Ordinary end) ∅ [].

Definition pool : object_heap obj :=
  list_to_map ((λ x, (x,Some (descriptor x))) <$> reserved).

Lemma pool_closed : heap_closed pool.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma pool_live x : live pool x.
Proof. apply check_live_exact. destruct x; vm_compute; reflexivity. Qed.

Lemma pool_available x : available pool x.
Proof. destruct x; [apply pool_live|done]. Qed.

Section Pool.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation runtime := (state (W := world) γ pool η).
  Local Notation owned := (accepted_ref (root γ)).

  Lemma initialize w :
    ⊢ |==> ∃ γ η, state (W := world) γ pool η w None ∗ root γ Source.
  Proof.
    iMod (bootstrap_graph pool {[+ Source +]} pool_closed
      (λ x _, pool_live x)) as (names) "([Hs _] & _ & Hsrc)".
    rewrite big_sepMS_singleton.
    iMod (ghost_var_alloc (w,None : option obj)) as (cell) "Hv".
    iModIntro. iExists names,cell. iFrame "Hsrc". iExists _. by iFrame.
  Qed.

  Context {A B : Type}.
  Variable fn : A -> world -> response B.
  Variable give : B -> option obj.
  Local Notation result := (api_result B obj).

  Definition returned (answer : result) :=
    match answer with Returned x => give x | Raised _ => None end.

  Definition call : binding Σ A result :=
    transition γ pool η (λ a w _, (fn a w, pending (fn a w).1)) (λ _, None) returned.

  Lemma call_spec a w Φ :
    runtime w None -∗
    (runtime (fn a w).2 (pending (fn a w).1) -∗ owned (returned (fn a w).1) -∗ Φ (fn a w).1) -∗
    run call a Φ.
  Proof.
    iIntros "Hw Hk". iExists w,None. iFrame.
    iSplit; first by iPureIntro; apply pool_available.
    iPureIntro. apply pool_available.
  Qed.

  Lemma realize_call : realizable call.
  Proof. apply realize_transition. Qed.
End Pool.
