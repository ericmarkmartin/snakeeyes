From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Pending Typing
  Refinement ReturnObject ReturnResources ReturnTyping.

(* A primitive's exceptional exit is also the exceptional exit of
   this frame. The regular result still flows to a continuation. *)
Definition on_raise {Σ W Id} (Q : W -> api_result Id Id -> iProp Σ) :
    postcondition Σ W Id :=
  λ w status, match status with Returned _ => False%I | Raised e => Q w (Raised e) end.

Section Combinators.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation check := (object_typed m γ δ heap extra).
  Local Notation env := (environment Σ W Id).
  Local Notation open_frame := (channel_context None).
  Implicit Types (Γ Δ : env) (Q : W -> api_result Id Id -> iProp Σ).

  Local Lemma open_evidence Γ w :
    evidence Γ w ⊢ evidence (open_frame Γ) (w,None).
  Proof.
    destruct Γ as [|t Γ]; first done.
    rewrite channel_evidence; last done. by iIntros "$".
  Qed.

  Lemma return_copy Γ zs i x next Q :
    names Γ !! i = Some x ->
    check ((x,unknown)::Γ) zs next Q ->
    check Γ zs (Copy i next) Q.
  Proof.
    intros Hi Hnext. have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyCopy with (x := x); first by rewrite channel_names.
    eapply typed_pre; last exact Hnext. split; first done.
    have Hsame s : evidence ((x,unknown)::open_frame Γ) s ⊣⊢ evidence (open_frame Γ) s
      by rewrite /evidence big_sepL_cons /= left_id.
    iIntros ([w ch]) "Henv". iEval (rewrite Hsame (channel_evidence _ _ _ Hne)) in "Henv".
    iDestruct "Henv" as "[%Hchan Henv]". simpl in Hchan. subst ch.
    iApply open_evidence. by iFrame.
  Qed.

  Lemma return_branch Γ zs i z yes no Q :
    zs !! i = Some z ->
    (z = 0%Z -> check Γ zs yes Q) ->
    (z ≠ 0%Z -> check Γ zs no Q) ->
    check Γ zs (IfZero i yes no) Q.
  Proof. intros Hi Hyes Hno. eapply TyIfZero; eassumption. Qed.

  Local Lemma result_indicator :
    separate_indicator extra -> separate_indicator (result_extra γ extra).
  Proof. intros Hsep s e. by rewrite /result_extra Hsep. Qed.

  Lemma return_raise Γ zs i e Q :
    names Γ !! i = Some e ->
    separate_indicator extra ->
    (∀ w, graph_runtime heap γ id extra w None -∗ evidence Γ w -∗
      ⌜exception_instance m w e⌝) ->
    (∀ w, evidence Γ w -∗ Q w (Raised e)) ->
    check Γ zs (RaiseLocal i) Q.
  Proof.
    intros Hi Hsep Hvalid Hpost. have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyRaiseLocal with (e := e); [by rewrite channel_names|by apply result_indicator| |].
    - iIntros ([w ch]) "Hw Henv". iEval (rewrite (channel_evidence _ _ _ Hne)) in "Henv".
      iDestruct "Henv" as "[%Hchan Henv]". simpl in Hchan. subst ch.
      iEval (rewrite empty_channel) in "Hw". by iApply (Hvalid with "Hw Henv").
    - iIntros ([w ch]) "Henv". iEval (rewrite (channel_evidence _ _ _ Hne)) in "Henv".
      iDestruct "Henv" as "[%Hchan Henv]". simpl in Hchan. subst ch.
      iExists (Raised e). iSplit; first done. by iApply Hpost.
  Qed.

  Context `{!ghost_varG Σ (machine_state W Id)}.

  Lemma return_call Γ Δ zs f i x next Q :
    names Γ !! i = Some x -> names Δ = names Γ ->
    (∀ token, operation_typed γ token heap extra (invoke_callback m f) Γ x
      (call_post Δ (on_raise Q))) ->
    check Δ zs next Q ->
    check Γ zs (Call (Invoke f) i next) Q.
  Proof.
    intros Hi Hnames Hcall Hnext.
    have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyCall with (x := x) (Δ := open_frame Δ);
      [by rewrite channel_names|by rewrite !channel_names| |exact Hnext].
    eapply lift_operation; [exact Hne|exact Hcall|].
    intros w [[]|e]; first apply open_evidence.
    iIntros "HQ". iExists (Raised e). by iFrame.
  Qed.

  Lemma return_item Γ (D : Id -> env) (P : Id -> Prop) zs i n x next Q :
    names Γ !! i = Some x ->
    (∀ token, operation_typed γ token heap extra (read_payload m n) Γ x
      (object_post γ D P (on_raise Q))) ->
    (∀ y, P y -> names (D y) = y :: names Γ) ->
    (∀ y, P y -> check (D y) zs next Q) ->
    check Γ zs (BindItem i n next) Q.
  Proof.
    intros Hi Hitem Hnames Hnext.
    have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyBindItem with (x := x) (D := λ y, open_frame (D y)) (P := P);
      [by rewrite channel_names| | |exact Hnext].
    - eapply lift_operation; [exact Hne|exact Hitem|].
      iIntros (w [y|e]) "H".
      + iDestruct "H" as "($ & $ & Henv)". by iApply open_evidence.
      + iExists (Raised e). by iFrame.
    - intros y Hy. rewrite !channel_names. by apply Hnames.
  Qed.

  Lemma return_try Γ Δ (D : Id -> env) (N : Prop) (P : Id -> Prop) zs f i x yes no Q :
    names Γ !! i = Some x -> names Δ = names Γ -> separate_indicator extra ->
    (∀ token, operation_typed γ token heap extra (invoke_callback m f) Γ x
      (try_post Δ D N P)) ->
    (∀ e, P e -> names (D e) = e :: names Γ) ->
    (N -> check Δ zs yes Q) ->
    (∀ e, P e -> check (D e) zs no Q) ->
    check Γ zs (TryCall (Invoke f) i yes no) Q.
  Proof.
    intros Hi Hnames Hsep Htry Hhandler Hyes Hno.
    have Hne : Γ ≠ [] by intros ->; rewrite /names /= lookup_nil in Hi.
    eapply TyTryCall with (x := x) (Δ := open_frame Δ) (D := λ e, open_frame (D e))
      (N := N) (P := P); [by rewrite channel_names|by rewrite !channel_names|
        by apply result_indicator| | |exact Hyes|exact Hno].
    - eapply lift_operation; [exact Hne|exact Htry|].
      iIntros (w [[]|e]) "[$ Henv]"; by iApply open_evidence.
    - intros e He. rewrite !channel_names. by apply Hhandler.
  Qed.
End Combinators.
