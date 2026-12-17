From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackGraph
  ParticipantSum GetattrService GetattrResume GetattrWP.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable reader : W -> Id.
  Variable arity : list Id -> W -> Id -> W -> Prop.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).

  (* The selected implementation need only be live on entry. A
     nested getter can unlink it before the temporary loan ends. *)
  Lemma graph_borrow_reader :
    (∀ w, live (heap w) (reader w)) ->
    ⊢ borrow_reader runtime hold reader.
  Proof.
    intros Hlive. iIntros "!>" (w) "[Hg He]". iDestruct "Hg" as (rs) "[Hs _]".
    iMod (root_acquire _ _ _ _ (Hlive w) with "Hs") as "[Hs Hr]".
    iModIntro. iFrame "Hr". iSplitL "Hs He"; first by iFrame "He"; iExists _; iFrame.
    iIntros (t e) "Hr [Hg He]". iDestruct "Hg" as (roots) "[Hs Herr]".
    iMod (root_release with "Hs Hr") as "Hs". iModIntro.
    iFrame "He". iExists _. by iFrame.
  Qed.

  Variable err : Id.
  Hypothesis Hcount : ∀ args w e t, AttrService.unpack args = None ->
    (arity args w e t <-> e = err ∧ t = w).
  Hypothesis Herror : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  Lemma graph_wrong_count : ⊢ wrong_count runtime arity.
  Proof.
    iIntros "!>" (raw w Hbad) "[Hg He]".
    iSplit; first by iPureIntro; exists err,w; apply Hcount.
    iIntros (e t Herr). apply (Hcount _ _ _ _ Hbad) in Herr as [-> ->].
    iDestruct "Hg" as (rs) "[Hs _]".
    iMod (root_acquire _ _ _ err (Herror w) with "Hs") as "[Hs Herror]".
    iMod (Hraise with "He") as "He". iModIntro.
    iFrame "He". iExists _. by iFrame.
  Qed.

  Context {Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable missing : Id -> bool.
  Variable clear : Id -> W -> W -> Prop.
  Variable p : procedures W Id Id Frame Native C K.
  Local Notation service := (AttrService.service reader missing clear arity).
  Variable member : participant_embedding service (program_part p).
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation shared := (physical δ runtime).
  Local Notation entry := (member_label member tt).

  Theorem graph_getattr_body :
    (∀ w, live (heap w) (reader w)) ->
    clear_matched missing clear runtime -∗ call_spec m shared hold (stack_call p δ) -∗
    body_spec m shared hold entry (stack_body p δ entry).
  Proof.
    intros Hlive. iIntros "Hclear Hcalls". iApply (getattr_body reader missing clear arity p member runtime hold δ
      with "[] [] Hclear [] Hcalls").
    - by iApply graph_borrow_reader.
    - iApply graph_wrong_count.
    - iApply graph_copy_reference.
  Qed.
End Graph.
