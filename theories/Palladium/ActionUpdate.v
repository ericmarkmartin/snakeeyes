From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources.

(* A proof polymorphic in the machine token describes an update of
   the underlying graph. This converse to typed_by_update lets a new
   language binding reuse existing operation proofs. *)
Section Update.
  Context {W A : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable action : Id -> W -> api_result A Id -> W -> Prop.
  Variable Γ : environment Σ W Id.
  Variable x : Id.
  Variable K : W -> api_result A Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation op δ := (operation_typed γ δ heap extra action Γ x K).

  Definition graph_update :=
    ∀ w, root γ x -∗ core w None -∗ evidence Γ w -∗
      ⌜enabled action x w⌝ ∗ (∀ out after, ⌜action x w out after⌝ ==∗
        root γ x ∗ core after (pending_error out) ∗ K after out).

  (* Retain the second half of a fresh token to determine the
     operation's starting world before exposing its successors. *)
  Lemma realize_update w :
    (∀ δ, op δ) ->
    root γ x -∗ core w None -∗ evidence Γ w ==∗
    ⌜enabled action x w⌝ ∗ (∀ out after, ⌜action x w out after⌝ ==∗
      root γ x ∗ core after (pending_error out) ∗ K after out).
  Proof.
    iIntros (Htyped) "Hx Hw Henv".
    iMod (ghost_var_alloc (w,(None : option Id))) as (δ) "[Ht Hcheck]".
    iPoseProof (Htyped δ w with "Hx [$Ht $Hw] Henv") as "H".
    iDestruct "H" as (before) "(Ht & %Hprogress & Hstep)".
    iDestruct (ghost_var_agree with "Hcheck Ht") as %[= <-].
    iModIntro. iSplit; first done. iIntros (out after Hstep).
    iMod (ghost_var_update_halves (after,pending_error out) with "Hcheck Ht") as "[Hcheck Ht]".
    iMod ("Hstep" $! out after with "[] Ht") as (actual) "(Hx & [Ht Hw] & HK)"; first done.
    iDestruct (ghost_var_agree with "Hcheck Ht") as %[= <-]. by iFrame.
  Qed.

  Lemma operation_update : (∀ δ, op δ) <-> graph_update.
  Proof.
    split; last by intros Hu δ; apply typed_by_update.
    iIntros (Htyped w) "Hx Hw Henv".
    iAssert ⌜enabled action x w⌝%I as %Hprogress.
    { iApply bupd_elim. iMod (realize_update w Htyped with "Hx Hw Henv") as "[%Hen _]". done. }
    iSplit; first done. iIntros (out after Hstep).
    iMod (realize_update w Htyped with "Hx Hw Henv") as "[_ Hnext]".
    by iApply ("Hnext" with "[]").
  Qed.
End Update.
