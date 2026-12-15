From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Refinement
  Framing ReturnObject ReturnResources ReturnTyping FrameTyping.

Section Results.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable R : iProp Σ.
  Implicit Types (Γ : environment Σ W Id) (P : W -> api_result Id Id -> iProp Σ).
  Local Notation returns_object := (object_typed m γ δ heap extra).

  Lemma resource_nonempty Γ :
    Γ ≠ [] -> with_resource R Γ ≠ [].
  Proof. by destruct Γ as [|[x T] rest]. Qed.

  Theorem object_frame Γ zs body P :
    Γ ≠ [] -> returns_object Γ zs body P ->
    returns_object (with_resource R Γ) zs body (λ w out, (P w out ∗ R)%I).
  Proof.
    intros Hne Hbody.
    have Hnames : names Γ ≠ [] by destruct Γ.
    have Hchannel : names (channel_context None Γ) ≠ [] by rewrite channel_names.
    eapply typed_consequence.
    - exact (typed_frame _ _ _ _ _ R _ _ _ _ Hbody Hchannel).
    - split; first by rewrite resource_names !channel_names resource_names.
      intros s. rewrite (resource_evidence _ _ _ Hchannel).
      rewrite (channel_evidence _ _ _ (resource_nonempty Γ Hne)) (channel_evidence _ _ _ Hne).
      by rewrite (resource_evidence _ _ _ Hnames) assoc.
    - iIntros (s status) "[H HR]". iDestruct "H" as (r Hr) "HP".
      iExists r. by iFrame.
  Qed.

  Context `{!ghost_varG Σ (machine_state W Id)}.
  Variable ε : gname.
  Implicit Types (Q : postcondition Σ W Id).

  (* A continuation receives the returned root automatically. The
     program proof chooses how to combine the callee's postcondition
     and the framed permission into the caller's refinement. *)
  Theorem call_with_resource Γ body P next Q :
    Γ ≠ [] -> returns_object Γ [] body P ->
    (∀ w y, graph_runtime heap γ id extra w None -∗ P w (Returned y) -∗ R -∗
      caller_ready m γ ε heap extra next Q w y) ->
    (∀ w e, P w (Raised e) -∗ R -∗ Q w (Raised e)) ->
    linked_typed m γ δ ε heap extra (with_resource R Γ) body next Q.
  Proof.
    intros Hne Hbody Hnext Herror. split; first by apply resource_nonempty.
    eexists. split; first by apply (object_frame _ _ _ _ Hne Hbody).
    split.
    - iIntros (w y) "Hw [HP HR]". by iApply (Hnext with "Hw HP HR").
    - iIntros (w e) "[HP HR]". by iApply (Herror with "HP HR").
  Qed.
End Results.
