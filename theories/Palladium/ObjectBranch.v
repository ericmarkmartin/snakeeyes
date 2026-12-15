From Stdlib Require Import ZArith Bool.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Analysis Infer ReturnObject ReturnResources ReturnTyping ReturnCalls ReturnScalarCall
  FrameAnalysis FrameFacts Refinement.

Section Rules.
  Context {Slot F : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable m : runtime_model (sequence_state Id) Id Slot F.
  Variable fault x : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post := (tracked_result fault x γ η).
  Local Notation check Γ zs body r := (object_typed m γ δ objects aux Γ zs body (post r)).
  Implicit Types (Γ Δ : environment Σ (sequence_state Id) Id) (zs : list Z).

  Lemma weaken_object Γ zs body a b :
    shape_widens (delivers_shape a) (delivers_shape b) ->
    (may_error a = true -> may_error b = true) ->
    check Γ zs body a -> check Γ zs body b.
  Proof.
    intros Hshape Herror Hbody. eapply typed_post; first exact Hbody.
    iIntros (w out) "H". iDestruct "H" as (r Hdecode) "H".
    iExists r. iSplit; first done. by iApply (weaken_shape _ _ _ _ _ _ _ _ Hshape Herror).
  Qed.

  Lemma object_choice Γ zs i z range yes no a b r :
    zs !! i = Some z -> contains range z ->
    (∀ ra, a = Some ra -> check Γ zs yes ra) ->
    (∀ rb, b = Some rb -> check Γ zs no rb) ->
    choose_object range a b = Some r -> check Γ zs (IfZero i yes no) r.
  Proof.
    intros Hi Hrange Hyes Hno. have Htest := classify_sound _ _ Hrange.
    rewrite /choose_object. destruct (classify range).
    - intros Ha. eapply TyIfZero; [exact Hi| |congruence]. intros _. by apply Hyes.
    - intros Hb. eapply TyIfZero; [exact Hi|congruence|]. intros _. by apply Hno.
    - destruct a as [ra|], b as [rb|]; try discriminate. intros [= <-].
      destruct (merge_shape_sound (delivers_shape ra) (delivers_shape rb)) as [Hleft Hright].
      eapply TyIfZero; first exact Hi.
      + intros _. eapply weaken_object; [exact Hleft|by simpl; intros ->|by apply Hyes].
      + intros _. eapply weaken_object; [exact Hright| |by apply Hno].
        simpl. by intros ->; rewrite orb_true_r.
  Qed.

  Lemma object_binding Γ zs i Δ measured next visit r :
    names Γ !! i = Some x -> names Δ = names Γ ->
    (∀ token, operation_typed γ token objects aux (size_action m) Γ x
      (bind_post m (λ _, Δ) (covers measured) (observed (admits fault measured)))) ->
    after_measurement measured visit = Some r ->
    (∀ range a, visit range = Some a ->
      ∀ z, contains range z -> check Δ (z::zs) next a) ->
    check Γ zs (BindLength i next) r.
  Proof.
    intros Hi Hnames Hop Hr Hnext. unfold after_measurement in Hr.
    eapply return_bind_length with (x := x) (P := covers measured) (D := λ _, Δ).
    - done.
    - intros token. eapply operation_evidence; [apply Hop|done|].
      intros w [n|e]; first done. iIntros "[%He ->]".
      destruct (success measured) as [range|] in Hr; last by injection Hr as <-.
      destruct (visit range) as [a|] in Hr; last discriminate.
      injection Hr as <-. iPureIntro. split; last done. by simpl; rewrite He.
    - done.
    - intros z. rewrite /covers. destruct (success measured) as [range|]; last done.
      destruct (visit range) as [a|] eqn:Ha; last discriminate.
      injection Hr as <-. intros Hz.
      eapply weaken_object with (a := a); last by eapply Hnext.
      + apply shape_widens_refl.
      + simpl. by intros ->; rewrite orb_true_r.
  Qed.
End Rules.
