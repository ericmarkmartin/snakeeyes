From Stdlib Require Import ZArith Bool PeanoNat.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer FrameAnalysis FrameFacts ObjectAnalysis InferSound FrameTyping.

Lemma caller_error_with mode unknown_read paths a next r :
  analyze_caller_with mode unknown_read paths a next = Some r ->
  may_error a = true -> exceptional r = true.
Proof.
  rewrite /analyze_caller_with. destruct (check_scope 1 0 next); last discriminate.
  destruct a as [[| |family info] b]; simpl; intros Hcheck ->.
  - by injection Hcheck as <-.
  - destruct (infer_live_with unknown_read next); last discriminate. by injection Hcheck as <-.
  - destruct (analyze_paths mode family (paths family) info next); last discriminate.
    by injection Hcheck as <-.
Qed.

Section Caller.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η ε : gname.
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Variable unknown_read : option report.
  Variable paths : array_kind -> read_step.
  Local Notation model := (runtime_layer (sequence_model limit fault) (hook_action fault) methods).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation ready := (caller_ready model γ ε objects aux).
  Local Notation check := (typed model γ ε objects aux).

  (* A length report on an arbitrary live value is optional. A
     runtime selecting user methods may require a stronger premise. *)
  Definition root_measurement :=
    ∀ Γ i r, (i < length (names Γ))%nat -> unknown_read = Some r ->
      check Γ (ReturnLength i) (post r).

  Lemma infer_live_checked body Γ r :
    root_measurement -> check_scope (length (names Γ)) 0 body = true ->
    infer_live_with unknown_read body = Some r -> check Γ body (post r).
  Proof.
    intros Hroot. induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in Γ, r |- *;
      intros Hscope Hresult; simpl in Hscope, Hresult;
      rewrite ?andb_true_iff ?Nat.ltb_lt in Hscope; try discriminate.
    - destruct Hscope as [Hi Hnext]. destruct (lookup_lt_is_Some_2 _ _ Hi) as [x Hx].
      eapply TyCopy; first exact Hx. by apply IH.
    - destruct Hscope as [Hi Hnext]. destruct (lookup_lt_is_Some_2 _ _ Hi) as [x Hx].
      destruct (passive f) eqn:Hpass; last discriminate.
      eapply TyCall with (x := x) (Δ := Γ); [done|done|by apply passive_operation|by apply IH].
    - by apply Hroot.
    - injection Hresult as <-. apply TyConstant. iIntros (w) "_". iPureIntro. by split.
  Qed.

  Definition caller_paths_correct :=
    ∀ y header family, paths_correct limit fault γ η ε y header family methods (paths family).

  Lemma caller_sound_with a next r :
    root_measurement -> caller_paths_correct ->
    analyze_caller_with mode unknown_read paths a next = Some r ->
    ∀ w y, core w None -∗ carries γ η (delivers_shape a) w y -∗ ready next (post r) w y.
  Proof.
    intros Hroot Hpaths. rewrite /analyze_caller_with.
    destruct (check_scope _ _ _) eqn:Hscope; last discriminate.
    destruct a as [[| |family info] b]; simpl.
    - by iIntros (_ w y) "_ []".
    - destruct (infer_live_with _ _) as [v|] eqn:Hlive; last discriminate. intros [= <-].
      iIntros (w y) "Hw _". iExists [(y,unknown)]. iFrame "Hw". iSplit; first done.
      iSplit; last by rewrite /evidence big_sepL_singleton.
      iPureIntro. eapply weaken_inferred; first apply added_error. by apply infer_live_checked.
    - destruct (analyze_paths _ _ _ _ _) as [v|] eqn:Hanalysis; last discriminate.
      intros [= <-]. iIntros (w y) "Hw H". iDestruct "H" as (header items Hcount) "Hrow".
      iExists (initial γ η y header family items (known_slot info)).
      iFrame "Hw". iSplit; first done. iSplit.
      + iPureIntro. eapply weaken_inferred; first apply added_error.
        rewrite /analyze_paths Hscope in Hanalysis.
        exact (infer_paths_sound mode limit fault γ η ε y header family methods (paths family)
          (Hpaths y header family) next 0 items info [] [] v Hscope Hcount ltac:(constructor) Hanalysis).
      + by rewrite /evidence /initial big_sepL_singleton.
  Qed.
End Caller.
