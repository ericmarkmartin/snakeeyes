From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer ReturnObject ReturnResources ReturnTyping ReturnCalls FrameAnalysis FrameFacts
  Items Refinement AbstractCalls Unreachable ObjectAnalysis
  ObjectSound InferSound FrameTyping.
From Stdlib Require Import Bool PeanoNat.

Section Live.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).

  (* The unknown case can rely on roots and the universal properties
     of length. No storage permission or dynamic slot is assumed. *)
  Theorem live_sound body Γ r :
    check_scope (length (names Γ)) 0 body = true ->
    infer_live limit body = Some r -> typed model γ δ objects aux Γ body (post r).
  Proof.
    induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in Γ, r |- *;
      intros Hscope Hresult; simpl in Hscope, Hresult;
      rewrite ?andb_true_iff ?Nat.ltb_lt -?lookup_lt_is_Some in Hscope; try discriminate.
    - destruct Hscope as [[x Hi] Hnext].
      eapply TyCopy; first exact Hi. by apply IH.
    - destruct Hscope as [[x Hi] Hnext]. destruct (passive f) eqn:Hpass; last discriminate.
      eapply TyCall with (x := x) (Δ := Γ); [done|done|by apply passive_operation|by apply IH].
    - destruct Hscope as [x Hi]. injection Hresult as <-.
      eapply TyLength with (x := x); first done.
      eapply typed_by_contract with (P := λ _, True); first apply length_contract.
      + by iIntros (w) "_ _".
      + iIntros (w out after _ Hstep) "_". apply size_exact in Hstep as [-> _].
        iPureIntro. apply unknown_sound.
    - injection Hresult as <-. apply TyConstant. iIntros (w) "_". iPureIntro. by split.
  Qed.
End Live.

Section Frames.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation ready := (caller_ready model γ ε objects aux).

  Lemma caller_error a next r :
    analyze_caller mode limit a next = Some r -> may_error a = true -> exceptional r = true.
  Proof.
    rewrite /analyze_caller. destruct (check_scope 1 0 next); last discriminate.
    destruct a as [[| |family info] b]; simpl; intros Hcheck ->.
    - by injection Hcheck as <-.
    - destruct (infer_live limit next); last discriminate. by injection Hcheck as <-.
    - destruct (analyze mode limit family info next); last discriminate. by injection Hcheck as <-.
  Qed.

  Lemma caller_sound a next r :
    analyze_caller mode limit a next = Some r ->
    ∀ w y, core w None -∗ carries γ η (delivers_shape a) w y -∗ ready next (post r) w y.
  Proof.
    rewrite /analyze_caller. destruct (check_scope _ _ _) eqn:Hscope; last discriminate.
    destruct a as [[| |family info] b]; simpl.
    - by iIntros (_ w y) "_ []".
    - destruct (infer_live _ _) as [v|] eqn:Hlive; last discriminate. intros [= <-].
      iIntros (w y) "Hw _". iExists [(y,unknown)]. iFrame "Hw". iSplit; first done.
      iSplit; last by rewrite /evidence big_sepL_singleton.
      iPureIntro. eapply weaken_report; first apply added_error.
      by apply live_sound.
    - destruct (analyze _ _ _ _ _) as [v|] eqn:Hanalysis; last discriminate. intros [= <-].
      iIntros (w y) "Hw H". iDestruct "H" as (header items Hcount) "Hrow".
      iExists (initial γ η y header family items (known_slot info)).
      iFrame "Hw". iSplit; first done. iSplit.
      + iPureIntro. eapply weaken_report; first apply added_error.
        exact (analyze_sound mode limit fault γ η ε y header family items info next v Hcount Hanalysis).
      + by rewrite /evidence /initial big_sepL_singleton.
  Qed.

  Theorem analyze_frames_sound x header family items info rows body next r :
    item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_frames mode limit family info rows body next = Some r ->
    linked_typed model γ δ ε objects aux
      (initial γ η x header family items (known_slot info)) body next (post r).
  Proof.
    intros Hmarks Hcount. rewrite /analyze_frames.
    destruct (analyze_objects _ _ _ _ _) as [a|] eqn:Hobj; last discriminate.
    intros Hcaller. split; first done. exists (object_facts fault γ η a). split.
    - exact (analyze_objects_sound mode limit fault γ η δ x header family items info rows
        body a Hmarks Hcount Hobj).
    - split; first by apply caller_sound.
      iIntros (w e) "%Herror". destruct Herror as [He ->].
      iPureIntro. split; last done. by eapply caller_error.
  Qed.
End Frames.
