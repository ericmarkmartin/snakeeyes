From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing
  ReturnObject ReturnResources.

Section Return.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation world := (result_world W Id).
  Local Notation model := (return_model m).
  Local Notation graph := (result_heap (Id := Id) heap).
  Local Notation aux := (result_extra γ extra).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation result := (api_result Id Id).
  Implicit Types (Γ : environment Σ W Id) (Q : W -> result -> iProp Σ).

  Definition object_typed Γ zs body Q :=
    typed_regs model γ δ graph aux (channel_context None Γ) zs body (object_ensures Q).

  (* Publish retains one root, then the existing exit rule drops
     every local root, including all aliases of the result. *)
  Lemma type_return_object Γ zs i x Q :
    names Γ !! i = Some x ->
    (∀ w, evidence Γ w ⊢ Q w (Returned x)) ->
    object_typed Γ zs (ReturnObject i) Q.
  Proof.
    intros Hi Hpost. have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyCall with (x := x) (Δ := channel_context (Some x) Γ).
    - by rewrite channel_names.
    - by rewrite !channel_names.
    - apply typed_by_update. iIntros ([w ch]) "Hx Hw Htypes".
      iEval (rewrite (channel_evidence _ _ _ Hne)) in "Htypes".
      iDestruct "Htypes" as "[%Hchan Henv]". simpl in Hchan. subst ch.
      iSplit. { iPureIntro. by exists (Returned tt), (w,Some x). }
      iIntros (out after [_ [-> ->]]).
      iMod (publish_root with "Hx Hw") as "[Hx Hw]".
      iModIntro. iFrame "Hx Hw". rewrite /call_post (channel_evidence _ _ _ Hne). by iFrame.
    - apply TyConstant. iIntros ([w ch]) "Htypes".
      iEval (rewrite (channel_evidence _ _ _ Hne)) in "Htypes".
      iDestruct "Htypes" as "[%Hchan Henv]". simpl in Hchan. subst ch.
      iExists (Returned x). iSplit; first done. by iApply Hpost.
  Qed.

  (* For a normal result the channel's root becomes the caller's
     resource. On an exception the runtime keeps the indicator root. *)
  Definition caller_owns (r : result) :=
    match r with Returned x => root γ x | Raised _ => emp%I end.

  Definition caller_post Q status :=
    (∃ w r, ⌜status = result_status r⌝ ∗
      machine_token δ ((w,result_channel r),pending_error r) ∗
      core w (pending_error r) ∗ caller_owns r ∗ Q w r)%I.

  Lemma transfer_result Q status :
    returns γ δ graph aux (object_ensures Q) status ⊣⊢ caller_post Q status.
  Proof.
    iSplit.
    - iDestruct 1 as ([w ch]) "([Ht Hw] & Hresult)".
      iDestruct "Hresult" as (r Hdecode) "HQ".
      apply decode_object_exact in Hdecode as [Hch ->]. simpl in Hch. subst ch.
      iEval (rewrite channel_graph) in "Hw". iDestruct "Hw" as "[Hw Hr]".
      iExists w, r. by destruct r; iFrame.
    - iDestruct 1 as (w r ->) "(Ht & Hw & Hr & HQ)".
      iExists (w,result_channel r). iSplitL "Ht Hw Hr".
      + rewrite /physical channel_graph. by destruct r; iFrame.
      + iExists r. by destruct r; iFrame.
  Qed.

  Context `{!invGS Σ}.

  Theorem object_wp Γ zs body Q w :
    Γ ≠ [] -> object_typed Γ zs body Q ->
    list_roots γ (names Γ) -∗ evidence Γ w -∗
    machine_token δ ((w,None),None) -∗ core w None -∗
    program_wp model δ (InFrame (names Γ) zs body) (caller_post Q).
  Proof.
    iIntros (Hne Htyped) "Hroots Henv Ht Hw".
    rewrite -(channel_names None Γ).
    iApply (program_wand with "[Hroots Henv Ht Hw]").
    { iApply (typed_regs_sound _ _ _ _ _ _ _ _ _ Htyped (w,None)).
      rewrite /frame channel_names (channel_evidence _ _ _ Hne) /physical empty_channel. by iFrame. }
    iIntros (status) "H". by rewrite -transfer_result.
  Qed.
End Return.
