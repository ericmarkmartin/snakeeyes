From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Resources Safety ReturnObject
  ReturnResources ReturnTyping.

Definition exit_identity {Id} (r : api_result Id Id) :=
  match r with Returned x => x | Raised e => e end.

Section Result.
  Context {W Slot F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable heap : W -> object_heap Id.
  Local Notation world := (result_world W Id).
  Local Notation model := (return_model m).
  Local Notation result := (api_result Id Id).

  (* This is a statement about the actual machine outcome. On both
     paths the reported identity exists in the final object graph. *)
  Definition object_exit (P : W -> result -> Prop)
      status (σ : machine_state world Id) :=
    ∃ r, decode_object σ.1.2 status = Some r ∧ σ.2 = pending_error r ∧
      heap_closed (heap σ.1.1) ∧ live (heap σ.1.1) (exit_identity r) ∧ P σ.1.1 r.

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id,
    !ghost_varG Σ (machine_state world Id)}.

  Lemma exit_live γ extra w r :
    graph_runtime heap γ id extra w (pending_error r) -∗ caller_owns γ r -∗
    ⌜heap_closed (heap w) ∧ live (heap w) (exit_identity r)⌝.
  Proof.
    iIntros "[Hg _] Hr". iDestruct "Hg" as (rs) "[Hs He]".
    iDestruct (store_closed with "Hs") as %Hclosed. iSplit; first done.
    destruct r; [by iApply (root_live with "Hs Hr")|by iApply (root_live with "Hs He")].
  Qed.

  Theorem object_adequacy xs body w P :
    xs ≠ [] ->
    (∀ δ, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜object_typed m γ δ heap extra Γ [] body Q⌝ ∗
      list_roots γ xs ∗ evidence Γ w ∗ graph_runtime heap γ id extra w None ∗
      (∀ after r, graph_runtime heap γ id extra after (pending_error r) -∗
        caller_owns γ r -∗ Q after r -∗ ⌜P after r⌝)) ->
    adequate (Λ := palladium model) NotStuck (Running xs body) ((w,None),None)
      (object_exit P).
  Proof.
    intros Hxs Hinit. apply (program_state_adequacy model Σ). iIntros (Hinv δ) "Ht".
    iApply (program_update model δ).
    iMod (Hinit δ) as (γ extra Γ Q Hnames Htyped) "(Hroots & Henv & Hw & Hpost)".
    subst xs. have Hne : Γ ≠ [] by intros ->.
    iPoseProof (object_wp m γ δ heap extra Γ [] body Q w Hne Htyped
      with "Hroots Henv Ht Hw") as "Hwp".
    iModIntro. iApply (program_wand with "Hwp"). iIntros (status) "H".
    iDestruct "H" as (after r ->) "(Ht & Hw & Hr & HQ)".
    iDestruct (exit_live with "Hw Hr") as %[Hclosed Hlive].
    iDestruct ("Hpost" with "Hw Hr HQ") as %HP.
    iExists ((after,result_channel r),pending_error r). iFrame "Ht".
    iPureIntro. exists r. split; first by apply decode_object_exact. done.
  Qed.
End Result.
