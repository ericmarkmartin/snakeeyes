From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization.

(* A total logical transition over a fixed graph of reserved identities.
   World-specific state lives in a separate exclusive cell. Each call
   consumes and issues at most one explicit root in addition to updating
   the exception indicator. This supports small executable protocols
   without choosing an ABI, a concrete allocator or a reference count. *)
Section Transition.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Local Notation owned := (accepted_ref (root γ)).

  Definition available (x : option Id) :=
    match x with None => True | Some obj => live pool obj end.

  Lemma take_root rs x :
    available x -> object_store γ pool rs ==∗
    ∃ next, object_store γ pool next ∗ owned x.
  Proof.
    destruct x as [obj|].
    - iIntros (Hx) "Hs". iMod (root_acquire _ _ _ obj Hx with "Hs") as "[Hs Hobj]".
      iModIntro. iExists _. by iFrame.
    - iIntros (_) "Hs". iModIntro. iExists rs. by iFrame.
  Qed.

  Lemma drop_root rs x :
    object_store γ pool rs -∗ owned x ==∗ ∃ next, object_store γ pool next.
  Proof.
    destruct x as [obj|].
    - iIntros "Hs Hobj". iMod (root_release _ _ _ obj with "Hs Hobj") as "Hs".
      iModIntro. by iExists _.
    - iIntros "Hs _". by iExists rs.
  Qed.

  Context {W A B : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable η : gname.
  Definition state (w : W) (err : option Id) : iProp Σ :=
    (∃ rs, object_store γ pool rs ∗ ghost_var η 1 (w,err) ∗ owned err)%I.

  Variable action : A -> W -> option Id -> B * W * option Id.
  Variable consume : A -> option Id.
  Variable issue : B -> option Id.

  Definition transition : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ w err, let reply := action a w err in
      ⌜available reply.2⌝ ∗ ⌜available (issue reply.1.1)⌝ ∗
      state w err ∗ owned (consume a) ∗
      (state reply.1.2 reply.2 -∗ owned (issue reply.1.1) -∗ Φ reply.1.1))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w err) "(%He & %Hx & Hw & Hin & Hout)".
    iExists w,err. iFrame. do 2 (iSplit; first done).
    iIntros "Hw Hx". iApply "Hk". by iApply ("Hout" with "Hw Hx").
  Defined.

  Lemma run_transition a w err Φ :
    let reply := action a w err in
    available reply.2 -> available (issue reply.1.1) ->
    state w err -∗ owned (consume a) -∗
    (state reply.1.2 reply.2 -∗ owned (issue reply.1.1) -∗ Φ reply.1.1) -∗
    run transition a Φ.
  Proof. iIntros (reply He Hx) "Hw Hin Hout". iExists w,err. by iFrame. Qed.

  Lemma realize_transition : realizable transition.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w err) "(%He & %Hx & Hw & Hin & Hout)".
    iDestruct "Hw" as (rs) "(Hs & Hv & Herr)".
    iMod (drop_root _ _ with "Hs Hin") as (ri) "Hs".
    iMod (drop_root _ _ with "Hs Herr") as (ro) "Hs".
    iMod (take_root _ _ He with "Hs") as (re) "[Hs He]".
    iMod (take_root _ _ Hx with "Hs") as (rx) "[Hs Hx]".
    iMod (ghost_var_update ((action a w err).1.2,(action a w err).2) with "Hv") as "Hv".
    iModIntro. iExists (action a w err).1.1. iApply ("Hout" with "[Hs Hv He] Hx").
    iExists rx. by iFrame.
  Qed.
End Transition.
