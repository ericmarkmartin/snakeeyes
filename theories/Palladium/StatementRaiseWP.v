From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP Phases PhaseWP PrimitiveJob
  HandlerAssets ManagerAssets StatementSlots WithTailRuns WithTailWP StatementRaise.

Section Services.
  Context {W Id : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable missing : inactive_service W Id.
  Variable runtime : handler_stack Id -> W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable δ : gname.

  (* Progress belongs to the reached site. Every outcome of that
     service must establish pending ownership on the updated world. *)
  Definition raise_control :=
    (□ ∀ s xs w, ⌜raise_ready missing s w⌝ -∗
      statement_spec (runtime s) hold fixed δ (bare_raise missing s)
        (raise_job missing s) xs w)%I.
End Services.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation graph w := (graph_state γ id (heap w)).

  Definition inactive_control (missing : inactive_service W Id) :=
    (□ ∀ w e u, ⌜missing w e u⌝ -∗ graph w None -∗ extra w ==∗
      graph u (Some e) ∗ extra u)%I.

  Lemma no_inactive_control : ⊢ inactive_control inactive_unavailable.
  Proof. by iIntros "!>" (w e u []). Qed.

  Lemma reserved_control x :
    (∀ w, live (heap w) x) -> ⊢ inactive_control (reserved_error x).
  Proof.
    intros Hlive. iIntros "!>" (w e u [-> ->]) "Hg $".
    iMod (graph_acquire _ _ _ _ _ (Hlive w) with "Hg") as "[Hg Hx]".
    iModIntro. rewrite (indicator_transfer _ _ _ (Some x)). by iFrame.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable η δ : gname.
  Variable fixed : iProp Σ.

  (* Re-raising preserves all handler slots and their ownership.
     The pending root is a copy, even when the active exception
     is inherited from an outer frame. *)
  Theorem managed_raise missing :
    inactive_control missing -∗
    raise_control missing (managed_runtime γ η δ heap extra) (root γ) fixed δ.
  Proof.
    iIntros "#Hmissing !>" (s xs w (e & t & Hex)) "Hf Hxs [(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (raise_step missing s xs) δ (w,None) with "Ht").
    { exists (xs,Raised e),(t,Some e). split; last split; try done. by exists e. }
    iIntros (out [u err] (_ & (x & Hx & ->) & Herr)) "Ht".
    change (err = Some x) in Herr. subst err. iExists u.
    iAssert (⌜bare_raise missing s xs w (xs,Raised x) u⌝)%I as "$".
    { iPureIntro. by exists x. }
    rewrite /raise_error /= in Hx. destruct (visible_handler s) as [y|] eqn:Hvis.
    - destruct Hx as [-> ->].
      iMod (reraise_handled γ id η _ s y Hvis with "[$Hg $Hs]") as "[Hg Hs]".
      by iModIntro; iFrame.
    - iMod ("Hmissing" with "[//] Hg Hextra") as "[Hg Hextra]".
      by iModIntro; iFrame.
  Qed.
End Graph.
