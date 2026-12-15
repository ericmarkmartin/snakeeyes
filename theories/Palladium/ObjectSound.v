From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer ReturnObject ReturnResources ReturnTyping ReturnCalls FrameAnalysis FrameFacts
  Items Refinement AbstractCalls Unreachable ObjectAnalysis ObjectBranch ObjectHandlers InferSound.
From Stdlib Require Import Bool PeanoNat.

Section Soundness.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Local Notation model := (runtime_layer (sequence_model limit fault) (hook_action fault) methods).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post := (tracked_result fault x γ η).
  Local Notation check Γ zs body r := (object_typed model γ δ objects aux Γ zs body (post r)).
  Local Notation row items info := (initial γ η x header family items (known_slot info)).
  Local Notation context ys items info := (receiver_env ys (row items info)).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id) (y : Id)
    (info : facts) (r : object_report) (ys items : list Id).

  Variable read : object_reader.

  (* The read must account for all operational outcomes. It chooses
     its successful payload independently of the ghost step token. *)
  Definition object_read_correct :=
    ∀ items info rows changed updated measured,
      predicts_count items (stored_count info) -> item_marks x items rows ->
      read info rows = Some (changed,updated,measured) ->
      ∃ after,
        predicts_count after (stored_count changed) ∧ item_marks x after updated ∧
        ∀ token, operation_typed γ token objects aux (size_action model)
          (row items info) x
          (bind_post model (λ _, row after changed) (covers measured)
            (observed (admits fault measured))).

  Definition object_paths_correct (paths : object_step) :=
    ∀ ys items info rows zs (body : code (result_call hook)) visit r,
      predicts_count items (stored_count info) -> item_marks x items rows ->
      paths info rows visit = Some r ->
      (∀ Γ after changed updated measured a,
        names Γ = names (context ys items info) ->
        predicts_count after (stored_count changed) -> item_marks x after updated ->
        (∀ token, operation_typed γ token objects aux (size_action model) Γ x
          (bind_post model (λ _, row after changed) (covers measured)
            (observed (admits fault measured)))) ->
        visit changed updated measured = Some a ->
        check Γ zs body a) ->
      check (context ys items info) zs body r.

  Lemma one_object_path : object_read_correct -> object_paths_correct (one_object_read read).
  Proof.
    intros Hread ys items info rows zs body visit r Hcount Hrows Hresult Hvisit.
    rewrite /one_object_read in Hresult.
    destruct (read info rows) as [[[changed updated] measured]|] eqn:Hm; last discriminate.
    destruct (Hread _ _ _ _ _ _ Hcount Hrows Hm) as (after & Hshape & Hupdated & Hop).
    eapply Hvisit; [done|exact Hshape|exact Hupdated| |exact Hresult].
    intros token. eapply operation_evidence; [apply Hop| |done].
    intros w. by rewrite receiver_evidence.
  Qed.

  (* The unknown locals include detached items. A known mark is the
     only way to reuse the receiver's permission through one of them. *)
  Theorem infer_object_effects_sound (paths : object_step) (Hread : object_paths_correct paths)
      body ys items info rows flags errs rs zs r :
    marks x (ys ++ [x]) flags -> marks fault (ys ++ [x]) errs -> item_marks x items rows ->
    predicts_count items (stored_count info) -> registers rs zs ->
    check_scope (length flags) (length rs) body = true ->
    infer_object_effects mode family paths info rows flags errs rs body = Some r ->
    check (context ys items info) zs body r.
  Proof.
    induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in ys, items, info, rows, flags, errs, rs, zs, r |- *;
      intros Hmarks Herrs Hrows Hcount Hregs Hscope Hresult; simpl in Hscope, Hresult;
      rewrite ?andb_true_iff ?Nat.ltb_lt in Hscope; try discriminate.
    - destruct Hscope as [Hi Hnext]. destruct (flags !! i) as [b|] eqn:Hb; last discriminate.
      destruct (marked_lookup _ _ _ _ _ Hmarks Hb) as (y & Hy & Heq).
      eapply return_copy with (x := y); first by rewrite receiver_names.
      apply (IH (y::ys) items info rows (b::flags) (default false (errs !! i)::errs) rs zs r);
        [by constructor|by apply copy_mark|done|done|done|done|done].
    - destruct Hscope as [Hi Hnext]. destruct (lookup_lt_is_Some_2 flags i Hi) as [b Hb].
      destruct (marked_lookup _ _ _ _ _ Hmarks Hb) as (y & Hy & Heq).
      destruct f as [f|].
      + destruct (always_aborts f) eqn:Hstop.
        { destruct f; try discriminate. injection Hresult as <-.
          eapply object_abort with (y := y); first by rewrite receiver_names.
          have Hlen := Forall2_length _ _ _ Hmarks. have Hsc := Forall2_length _ _ _ Hregs.
          rewrite receiver_names. by rewrite -Hlen Hsc in Hnext. }
        rewrite Hb in Hresult. destruct (can_invoke family f b) eqn:Hallow; last discriminate.
        destruct (infer_object_effects _ _ _ _ _ _ _ _ _) as [a|] eqn:Hrec in Hresult; last discriminate.
        injection Hresult as <-. eapply (abstract_invoke mode) with (y := y) (alias := b);
          [by rewrite receiver_names|done|done|].
        * eapply IH; [exact Hmarks|exact Herrs|by apply marks_after|by apply update_count|done|done|exact Hrec].
      + destruct next; try discriminate. destruct value; try discriminate.
        rewrite Hb in Hresult. injection Hresult as <-.
        eapply publish_local with (y := y); [by rewrite receiver_names|done|done].
    - destruct Hscope as [_ Hnext].
      destruct (flags !! i) as [[|]|] eqn:Hb; try discriminate.
      have Hi := marked_receiver _ _ _ _ Hmarks Hb.
      eapply (Hread ys items info rows zs _ _ r Hcount Hrows Hresult).
      intros Γ after changed updated measured a Hnames Hshape Hupdated Hop Hstep.
      eapply object_binding with (Δ := context ys after changed); [ | | |exact Hstep|].
      + by rewrite Hnames receiver_names.
      + by rewrite Hnames !receiver_names.
      + intros token. eapply operation_evidence; first apply Hop.
        * done.
        * intros w [n|e]; last done. by rewrite /bind_post receiver_evidence.
      + intros range b Hb' z Hz.
        apply (IH ys after changed updated flags errs (range::rs) (z::zs) b);
          [done|done|done|done|by constructor|done|done].
    - destruct (rs !! i) as [range|] eqn:Hrange; last discriminate.
      destruct (register_value rs zs i range Hregs Hrange) as (z & Hz & Hin).
      eapply object_choice; [exact Hz|exact Hin| | |exact Hresult].
      + intros ra Ha. eapply IHyes; try eassumption. tauto.
      + intros rb Hb. eapply IHno; try eassumption. tauto.
    - destruct Hscope as [_ Hnext].
      destruct (flags !! i) as [[|]|] eqn:Hb; try discriminate.
      have Hi := marked_receiver _ _ _ _ Hmarks Hb.
      destruct rows as [bits|]; rewrite /read_summary in Hresult.
      + have Hitem := index_marks _ _ _ n Hrows.
        destruct (at_index bits n) as [b|] eqn:Hat.
        * destruct Hitem as (y & Hy & Heq).
          eapply abstract_read; [by rewrite receiver_names|congruence|].
          intros z Hz. rewrite Hy in Hz. injection Hz as <-.
          apply (IH (y::ys) items info (Some bits) (b::flags) (false::errs) rs zs r);
            [by constructor|by constructor|done|done|done|done|done].
        * injection Hresult as <-.
          eapply abstract_read; [by rewrite receiver_names|done|congruence].
      + destruct (infer_object_effects _ _ _ _ _ _ _ _ _) as [a|] eqn:Hrec in Hresult; last discriminate.
        injection Hresult as <-. eapply abstract_read; [by rewrite receiver_names|done|].
        intros y _. apply add_object_error.
        apply (IH (y::ys) items info None (false::flags) (false::errs) rs zs a);
          [by constructor|by constructor|done|done|done|done|done].
    - destruct f as [f|]; last discriminate.
      destruct Hscope as [[Hi Hyes] Hno].
      destruct (flags !! i) as [b|] eqn:Hb; last discriminate.
      destruct (can_invoke family f b) eqn:Hall; last discriminate.
      destruct (marked_lookup _ _ _ _ _ Hmarks Hb) as (y & Hy & Heq).
      eapply (object_try mode) with (y := y) (alias := b);
        [by rewrite receiver_names|done|done| | |exact Hresult].
      + intros a Ha. eapply IHyes;
          [exact Hmarks|done|by apply marks_after|by apply update_count|done|done|exact Ha].
      + intros a Ha. apply (IHno (fault::ys) items info rows (false::flags) (true::errs) rs zs a);
          [by constructor|by constructor|done|done|done|done|done].
    - destruct (default false (errs !! i)) eqn:He; last discriminate.
      injection Hresult as <-. eapply object_reraise. rewrite receiver_names.
      by eapply fault_index.
  Qed.

  Theorem infer_object_paths_sound (paths : object_step) (Hread : object_paths_correct paths)
      body ys items info rows flags rs zs r :
    marks x (ys ++ [x]) flags -> item_marks x items rows ->
    predicts_count items (stored_count info) -> registers rs zs ->
    check_scope (length flags) (length rs) body = true ->
    infer_object_paths mode family paths info rows flags rs body = Some r ->
    check (context ys items info) zs body r.
  Proof.
    intros Hmarks Hrows Hcount Hregs Hscope Hresult.
    apply (infer_object_effects_sound paths Hread body ys items info rows flags
      (replicate (length flags) false) rs zs r); try done.
    by rewrite -(Forall2_length _ _ _ Hmarks); apply no_catches.
  Qed.

  Corollary analyze_object_paths_sound paths items info rows body r :
    object_paths_correct paths -> item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_object_paths mode family paths info rows body = Some r ->
    check (row items info) [] body r.
  Proof.
    intros Hread Hrows Hcount. rewrite /analyze_object_paths.
    destruct (check_scope _ _ _) eqn:Hscope; last discriminate. intros Hresult.
    apply (infer_object_paths_sound paths Hread body [] items info rows [true] [] [] r);
      [by constructor; last constructor|done|done|constructor|done|done].
  Qed.

  Theorem infer_object_with_sound (Hread : object_read_correct)
      body ys items info rows flags rs zs r :
    marks x (ys ++ [x]) flags -> item_marks x items rows ->
    predicts_count items (stored_count info) -> registers rs zs ->
    check_scope (length flags) (length rs) body = true ->
    infer_object_with mode family read info rows flags rs body = Some r ->
    check (context ys items info) zs body r.
  Proof. by apply (infer_object_paths_sound _ (one_object_path Hread)). Qed.

  Corollary analyze_object_with_sound items info rows body r :
    object_read_correct -> item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_object_with mode family read info rows body = Some r ->
    check (row items info) [] body r.
  Proof. intros Hread. by apply (analyze_object_paths_sound _ _ _ _ _ _ (one_object_path Hread)). Qed.
End Soundness.

(* The original checker is the no-measurement case. Its public
   postcondition only describes the shape of the returned object. *)
Section Primitive.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation post := (object_facts fault γ η).
  Local Notation check Γ body r := (object_typed model γ δ objects aux Γ [] body (post r)).
  Local Notation row items info := (initial γ η x header family items (known_slot info)).
  Local Notation context ys items info := (receiver_env ys (row items info)).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id) (y : Id)
    (info : facts) (r : object_report) (ys items : list Id).

  Lemma primitive_object_correct :
    object_read_correct limit fault γ η x header family (invoke_length model) (primitive_object_read limit).
  Proof.
    intros items info rows changed updated measured Hcount Hrows [= <- <- <-].
    exists items. split; first done. split; first done.
    intros token. exact (primitive_operation limit fault γ η token x header family 0 items info Hcount).
  Qed.

  Theorem infer_objects_sound body ys items info rows flags r :
    marks x (ys ++ [x]) flags -> item_marks x items rows ->
    predicts_count items (stored_count info) ->
    check_scope (length flags) 0 body = true ->
    infer_objects mode family info rows flags body = Some r ->
    check (context ys items info) body r.
  Proof.
    intros Hmarks Hrows Hcount Hscope Hinfer.
    eapply typed_post.
    - eapply (infer_object_with_sound mode limit fault γ η δ x header family
        (invoke_length model) no_reader ltac:(intros ? ? ? ? ? ? _ _ Hbad; discriminate)
        body ys items info rows flags [] [] r);
        [done|done|done|constructor|done|done].
    - iIntros (w out) "H". iDestruct "H" as (result Hdecode) "H".
      iExists result. iSplit; first done. by iApply forget_alias.
  Qed.

  Corollary analyze_objects_sound items info rows body r :
    item_marks x items rows -> predicts_count items (stored_count info) ->
    analyze_objects mode family info rows body = Some r ->
    check (row items info) body r.
  Proof.
    intros Hrows Hcount. rewrite /analyze_objects /analyze_object_with /analyze_object_paths.
    destruct (check_scope _ _ _) eqn:Hscope; last discriminate. intros Hresult.
    apply (infer_objects_sound body [] items info rows [true] r);
      [by constructor; last constructor|done|done|done|done].
  Qed.
End Primitive.
