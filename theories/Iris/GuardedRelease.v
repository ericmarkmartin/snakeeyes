From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextEdge RetainedSwap.
From SnakeEyes.Iris Require Import Contract Ownership Transfer Realization RegisteredContext.
Require SnakeEyes.Iris.RegisteredAlias.

(* A restricted release operation for occupied slots. In the actual
   current graph another occurrence must remain after the decrement.
   The caller cannot choose a different count or indicator to satisfy
   the guard without supplying its authoritative state. *)
Section Guard.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable slot : W -> option Id.
  Local Notation state := (storage γ η site slot).
  Local Notation picture w := (heap site (slot w)).
  Local Notation index := (W * gmultiset Id * option Id)%type.

  Definition action : binding Σ Id unit :=
    transfer (λ x (i : index),
      (⌜kept (picture i.1.1) i.1.2 i.2 x⌝ ∗ root γ x ∗ state i.1.1 (save i.1.2 x) i.2)%I)
      (λ _ i,state i.1.1 i.1.2 i.2) (λ _ _,tt).

  Theorem realize : realizable action.
  Proof.
    apply transfer_realizable. iIntros (x [[w rs] err]) "(_ & Hx & Hw & $)".
    by iApply (RegisteredAlias.release γ (picture w) η w rs err (Some x) with "Hw Hx").
  Qed.

  Lemma run_guarded w rs err x :
    kept (picture w) rs err x ->
    root γ x -∗ state w (save rs x) err -∗
    run action x (λ _,state w rs err).
  Proof.
    iIntros (Hguard) "Hx Hw". iExists (w,rs,err). iSplitL.
    - simpl. by iFrame.
    - by iIntros "$".
  Qed.
End Guard.
