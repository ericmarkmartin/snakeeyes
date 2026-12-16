From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing GraphEdit.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization Tracing
  MethodGraph TracingUpdates GraphTransition.

Section Updates.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.

  Lemma apply_edit h k rs :
    graph_edit h k -> tracing_state γ h rs ==∗ tracing_state γ k rs.
  Proof.
    induction 1; iIntros "Hs".
    - by iFrame.
    - by iApply (traced_put_attribute with "Hs").
    - by iApply (traced_allocate with "Hs").
    - iMod (IHgraph_edit1 with "Hs") as "Hs". by iApply IHgraph_edit2.
  Qed.

  Context {W A B : Type} `{!ghost_varG Σ (W * option Id)}.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation owned := (accepted_ref (root γ)).

  Definition edit_state (w : W) (err : option Id) : iProp Σ :=
    (∃ rs, tracing_state γ (heap w) rs ∗ ghost_var η 1 (w,err) ∗ owned err)%I.

  Lemma edit_root w err x :
    edit_state w err -∗ root γ x -∗ ⌜live (heap w) x⌝.
  Proof.
    iIntros "Hw Hx". iDestruct "Hw" as (rs) "([Hs _] & _)".
    by iApply (root_live with "Hs Hx").
  Qed.

  Lemma edit_pending w err : edit_state w err -∗ ⌜available (heap w) err⌝.
  Proof.
    destruct err as [e|]; last by iIntros "_".
    iIntros "Hw". iDestruct "Hw" as (rs) "([Hs _] & _ & He)".
    by iApply (root_live with "Hs He").
  Qed.

  Variable action : A -> W -> option Id -> B * W * option Id.
  Variable consume : A -> option Id.
  Variable issue : B -> option Id.

  (* Validate roots against the new heap. A service can return a newly
     allocated identity. Old roots remain live across the edit and can
     be relinquished once their replacements have been acquired. *)
  Definition edit_step : binding Σ A B.
  Proof.
    refine {| run := λ a Φ, (∃ w err, let reply := action a w err in
      ⌜graph_edit (heap w) (heap reply.1.2)⌝ ∗
      ⌜available (heap reply.1.2) reply.2⌝ ∗
      ⌜available (heap reply.1.2) (issue reply.1.1)⌝ ∗
      edit_state w err ∗ owned (consume a) ∗
      (edit_state reply.1.2 reply.2 -∗ owned (issue reply.1.1) -∗ Φ reply.1.1))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w err) "(%Hg & %He & %Hx & Hw & Hin & Hout)".
    iExists w,err. iFrame. do 3 (iSplit; first done).
    iIntros "Hw Hx". iApply "Hk". by iApply ("Hout" with "Hw Hx").
  Defined.

  Lemma run_edit a w err Φ :
    let reply := action a w err in
    graph_edit (heap w) (heap reply.1.2) ->
    available (heap reply.1.2) reply.2 -> available (heap reply.1.2) (issue reply.1.1) ->
    edit_state w err -∗ owned (consume a) -∗
    (edit_state reply.1.2 reply.2 -∗ owned (issue reply.1.1) -∗ Φ reply.1.1) -∗
    run edit_step a Φ.
  Proof. iIntros (reply Hg He Hx) "Hw Hin Hout". iExists w,err. by iFrame. Qed.

  Lemma run_preserving a w err Φ :
    let reply := action a w err in
    graph_edit (heap w) (heap reply.1.2) -> reply.2 = err ->
    available (heap reply.1.2) (issue reply.1.1) ->
    edit_state w err -∗ owned (consume a) -∗
    (edit_state reply.1.2 err -∗ owned (issue reply.1.1) -∗ Φ reply.1.1) -∗
    run edit_step a Φ.
  Proof.
    iIntros (reply Hg He Hx) "Hw Hin Hout". iDestruct (edit_pending with "Hw") as %Herr.
    iApply (run_edit with "Hw Hin"); [done| |done|].
    - rewrite He. destruct err as [e|]; last done. exact (edit_live _ _ Hg e Herr).
    - by rewrite He.
  Qed.

  Lemma realize_edit : realizable edit_step.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w err) "(%Hg & %He & %Hx & Hw & Hin & Hout)".
    iDestruct "Hw" as (rs) "(Hs & Hv & Herr)".
    iMod (apply_edit _ _ _ Hg with "Hs") as "[Hs Hfacts]".
    iMod (take_root _ _ _ _ He with "Hs") as (re) "[Hs He]".
    iMod (take_root _ _ _ _ Hx with "Hs") as (rx) "[Hs Hx]".
    iMod (drop_root with "Hs Hin") as (ri) "Hs".
    iMod (drop_root with "Hs Herr") as (ro) "Hs".
    iMod (ghost_var_update ((action a w err).1.2,(action a w err).2) with "Hv") as "Hv".
    iModIntro. iExists (action a w err).1.1.
    iApply ("Hout" with "[Hs Hfacts Hv He] Hx"). iExists ro. by iFrame.
  Qed.
End Updates.
