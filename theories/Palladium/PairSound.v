From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis PairFacts FrameFacts
  FrameAnalysis ObjectAnalysis Items ActionUpdate PairOperations
  Refinement Unreachable InferSound ListEdits PairEdits CellAliases CellFacts CellEdits CaughtFacts CaughtEffects CallbackTiming
  ListTransfer TransferCells TransferFacts PairTransfers.
From Stdlib Require Import Bool PeanoNat.

Section Analysis.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable receivers : duo Id.
  Variable headers : duo (sequence_header Id).
  Variable profile : pair_profile.
  Local Notation model := (paired_model limit fault receivers).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation result r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation classes := (classes_match headers profile).
  Local Notation rec s := (pick receivers s).
  Local Notation hdr s := (pick headers s).
  Local Notation kind s := (pick (families profile) s).
  Implicit Types (ys : list Id) (rows : duo (list Id)) (info : duo facts) (r : report)
    (s : side) (w : sequence_state Id).
  Local Notation env := (pair_env γ η receivers headers profile).
  Local Notation ids ys := (ys ++ [receivers.1;receivers.2]).
  Local Notation check Γ zs body r := (typed_regs model γ δ objects aux Γ zs body (result r)).
  Hypothesis distinct : separate receivers.
  Hypothesis class_relation : classes.
  Implicit Types (zs : list Z) (rs : list interval) (hs : list hint) (Γ : environment Σ (sequence_state Id) Id).

  Lemma select_receiver ys hs i s :
    valid_hints receivers (ids ys) hs -> receiver_at hs i = Some s ->
    ids ys !! i = Some (rec s).
  Proof.
    intros Hvalid. rewrite /receiver_at. destruct (hs !! i) as [h|] eqn:Hi; last done.
    by intros Hknown; eapply known_origin.
  Qed.

  Lemma pair_measure ys rows info hs i y :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    ids ys !! i = Some y ->
    ∀ w, core w None -∗ evidence (env ys rows info) w -∗
      ⌜admits fault (read_length limit hs i info) (length_result (inspect_length limit fault w y))⌝.
  Proof.
    intros Hvalid Hcounts Hy.
    iIntros (w) "Hw Henv". rewrite /read_length.
    destruct (receiver_at hs i) as [s|] eqn:Hs; last by iPureIntro; apply unknown_sound.
    have Hi := select_receiver _ _ _ _ Hvalid Hs. rewrite Hi in Hy. injection Hy as <-.
    iEval (rewrite (pair_evidence _ _ _ _ _ _ _ _ _ s)) in "Henv".
    iDestruct "Henv" as "[[Hpub %Hslot] _]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hconsistent Hrow].
    iPureIntro. exact (measurement_sound limit fault w _ _ _ _ (pick info s)
      Hconsistent Hrow (Hcounts s) Hslot).
  Qed.

  Lemma pair_length ys rows info hs zs i y :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    ids ys !! i = Some y ->
    check (env ys rows info) zs (ReturnLength i) (read_length limit hs i info).
  Proof.
    intros Hvalid Hcounts Hy. eapply TyLength with (x := y); first by rewrite pair_names.
    eapply typed_by_contract with (P := λ w, admits fault (read_length limit hs i info)
      (length_result (inspect_length limit fault w y))); first apply length_contract.
    - exact (pair_measure _ _ _ _ _ _ Hvalid Hcounts Hy).
    - iIntros (w out after Hresult Hstep) "_". apply size_exact in Hstep as [-> _]. done.
  Qed.

  Lemma pair_bind ys rows info hs zs i y next r :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    ids ys !! i = Some y ->
    (∀ range, success (read_length limit hs i info) = Some range ->
      ∀ z, contains range z -> check (env ys rows info) (z::zs) next r) ->
    (exceptional (read_length limit hs i info) = true -> exceptional r = true) ->
    check (env ys rows info) zs (BindLength i next) r.
  Proof.
    intros Hvalid Hcounts Hy Hnext Herror.
    eapply TyBindLength with (x := y) (P := covers (read_length limit hs i info))
      (D := λ _, env ys rows info); [by rewrite pair_names| |done|].
    - eapply typed_by_contract with (P := λ w, admits fault (read_length limit hs i info)
        (length_result (inspect_length limit fault w y))); first apply length_contract.
      + exact (pair_measure _ _ _ _ _ _ Hvalid Hcounts Hy).
      + iIntros (w out after Hresult Hstep) "Henv". apply size_exact in Hstep as [-> ->].
        destruct (inspect_length limit fault w y) as [n|e]; first by iFrame.
        destruct Hresult as [He ->]. iPureIntro. split; [by apply Herror|done].
    - intros z. rewrite /covers. destruct (success _) as [range|] eqn:Hrange; last done.
      by apply (Hnext range).
  Qed.

  Section Reading.
  (* A dynamic measurement can change either row and its class.
     The old aliases still refer to the same objects. Facts about
     their stored indices must be established again for each path. *)
  Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
  Local Notation active := (runtime_layer model (invoke_callback model) methods).
  Local Notation check_step Γ zs body r := (typed_regs active γ δ objects aux Γ zs body (result r)).
  Local Notation step_post next r := (bind_post active (λ _, next) (covers r) (result r)).

  Definition pair_reader_correct (reader : pair_reader) :=
    ∀ ys rows info mem hs i y zs (body : code paired_call) visit r,
      valid_hints receivers (ids ys) hs -> counts_match rows info ->
      memory_valid (ids ys) rows mem -> ids ys !! i = Some y ->
      reader hs i info mem visit = Some r ->
      (∀ Γ rows' changed saved measured reply,
        names Γ = ids ys ->
        counts_match rows' changed ->
        memory_valid (ids ys) rows' saved ->
        operation_typed γ δ objects aux (size_action active) Γ y
          (step_post (env ys rows' changed) measured) ->
        visit changed saved measured = Some reply ->
        check_step Γ zs body reply) ->
      check_step (env ys rows info) zs body r.

  Lemma guard_branches ys rows info hs zs i h y s yes no a b r :
    valid_hints receivers (ids ys) hs -> hs !! i = Some h -> ids ys !! i = Some y ->
    (∀ t, a = Some t -> valid_hints receivers (ids ys) (after_test s true h hs) ->
      check_step (env ys rows info) zs yes t) ->
    (∀ t, b = Some t -> valid_hints receivers (ids (fault::ys)) (after_test s false h hs) ->
      check_step (env (fault::ys) rows info) zs no t) ->
    join_test s h a b = Some r ->
    check_step (env ys rows info) zs (TryCall (RequireIdentity s) i yes no) r.
  Proof.
    intros Hvalid Hi Hy Hyes Hno Hjoin.
    eapply TyTryCall with (x := y) (Δ := env ys rows info) (D := λ e, env (e::ys) rows info)
      (N := y = rec s) (P := λ e, e = fault ∧ y ≠ rec s);
      [by rewrite pair_names|done|done|apply pair_guard|done| |].
    - intros Heq.
      destruct (refine_origin _ _ _ _ _ _ s true distinct Hvalid Hi Hy
        (bool_decide_eq_true_2 _ Heq)) as [Htest Href].
      destruct (selected_branch _ _ _ _ _ _ Htest Hjoin) as (t & Ht & Hle).
      by eapply weaken_inferred; [exact Hle|apply Hyes].
    - intros e [-> Hne].
      destruct (refine_origin _ _ _ _ _ _ s false distinct Hvalid Hi Hy
        (bool_decide_eq_false_2 _ Hne)) as [Htest Href].
      destruct (selected_branch _ _ _ _ _ _ Htest Hjoin) as (t & Ht & Hle).
      eapply weaken_inferred; first exact Hle. apply Hno; first done. by apply fresh_origin.
  Qed.

  Lemma pair_abort Γ zs i y next :
    names Γ !! i = Some y -> check_scope (length (names Γ)) (length zs) next = true ->
    check_step Γ zs (Call (ApplyHook AbortCall) i next) only_error.
  Proof.
    intros Hi Hscope. eapply TyCall with (x := y) (Δ := unreachable Γ);
      [done|apply same_unreachable_names| |].
    - apply typed_by_update. iIntros (w) "Hy Hw _". iSplit.
      { iPureIntro. by exists (Raised fault), w. }
      iIntros (out after [-> ->]). iMod (raise_fault with "Hw") as "Hw". by iFrame.
    - eapply type_unreachable; [done|exact Hi|done].
  Qed.

  (* Descriptors and sparse cell aliases are logical facts. Reads use
     an existing descriptor only if that cell still holds its object. *)
  Theorem scan_reader_sound reader (sound_read : pair_reader_correct reader)
      body ys rows info mem hs errs rs zs r :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    memory_valid (ids ys) rows mem -> marks fault (ids ys) errs ->
    registers rs zs -> check_scope (length hs) (length rs) body = true ->
    scan_reader mode profile reader info mem hs errs rs body = Some r ->
    check_step (env ys rows info) zs body r.
  Proof.
    induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in ys, rows, info, mem, hs, errs, rs, zs, r |- *;
      intros Hvalid Hcounts Hmem Herrs Hregs Hscope Hresult; simpl in Hscope, Hresult;
      rewrite ?andb_true_iff ?Nat.ltb_lt in Hscope; try discriminate;
      have Hlen := hint_count _ _ _ Hvalid.
    - destruct Hscope as [_ Hnext]. destruct (hs !! i) as [h|] eqn:Hi; last discriminate.
      destruct (copy_origin _ _ _ _ _ Hvalid Hi) as (y & Hy & Hcopy).
      eapply TyCopy with (x := y); first by rewrite pair_names.
      apply (IH (y::ys) rows info mem (h::hs) (default false (errs !! i)::errs) rs zs r);
        [done|done|by apply memory_push|by eapply copy_mark|done|done|done].
    - destruct f as [f|s|op|f|op]; [|discriminate| | |]; destruct Hscope as [Hi Hnext].
      4:{ destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
          destruct (kind s) eqn:Hfamily; try discriminate.
          eapply TyCall with (x := rec s)
            (Δ := env ys (transfer_rows op s rows) (transfer_effect op mode s info));
            [rewrite pair_names; by eapply select_receiver|by rewrite !pair_names|by apply pair_transfer|].
          apply (IH ys (transfer_rows op s rows) (transfer_effect op mode s info)
            (transfer_memory op mode s info mem) hs errs rs zs r);
            [done|by apply transfer_counts|by apply transfer_memory_valid|done|done|done|done]. }
      3:{ have Hreglen : length rs = length zs by apply (Forall2_length contains).
          have Hnext' : check_scope (length (names (env ys rows info))) (length zs) next = true
            by rewrite pair_names Hlen -Hreglen.
          destruct (independent_hook f) eqn:Hfree.
          - rewrite -Hlen in Hi. destruct (lookup_lt_is_Some_2 _ _ Hi) as [y Hy].
            eapply inferred_after with (x := y) (Δ := env ys rows info);
              [by rewrite pair_names|done| |exact Hnext'| |exact Hresult].
            + intros token. by apply independent_action.
            + intros a Ha. by apply (IH ys rows info mem hs errs rs zs a).
          - destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
            destruct (allowed _ _) eqn:Hallow; last discriminate.
            eapply inferred_after with (x := rec s)
              (Δ := env ys (rows_step receivers f s rows) (pair_effect mode profile f s info));
              [rewrite pair_names; by eapply select_receiver|by rewrite !pair_names|
               |exact Hnext'| |exact Hresult].
            + intros token. by apply pair_action.
            + intros a Ha. apply (IH ys (rows_step receivers f s rows) (pair_effect mode profile f s info)
                (hook_memory mode info f s mem) hs errs rs zs a);
                [done|by apply pair_counts| |done|done|done|done].
              apply memory_after_hook; [done|apply Hcounts]. }
      2:{ destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
          destruct (kind s) eqn:Hfamily; try discriminate.
          have Hname := select_receiver _ _ _ _ Hvalid Hs.
          destruct (edit_items (pick receivers) op (pick rows s)) as [xs|] eqn:Hedit.
          - destruct (edit_success_report _ _ _ _ _ _ _ (Hcounts s) Hedit Hresult)
              as (a & Ha & Hle).
            eapply TyCall with (x := rec s)
              (Δ := env ys (change_one s xs rows) (edit_effect mode op s info)).
            + by rewrite pair_names.
            + by rewrite !pair_names.
            + by apply pair_edit_success.
            + eapply weaken_inferred; first exact Hle.
              apply (IH ys (change_one s xs rows) (edit_effect mode op s info)
                (edit_memory mode info op s mem) hs errs rs zs a);
                [done|by eapply edit_counts| |done|done|done|done].
              apply memory_after_edit; [done|apply Hcounts|done].
          - eapply TyCall with (x := rec s) (Δ := unreachable (env ys rows info)).
            + by rewrite pair_names.
            + apply same_unreachable_names.
            + apply pair_edit_failure; [done|done|].
              exact (edit_failure_report _ _ _ _ _ _ (Hcounts s) Hedit Hresult).
            + have Hreglen : length rs = length zs by apply (Forall2_length contains).
              eapply type_unreachable with (x := rec s) (i := i);
                [done|by rewrite pair_names|by rewrite pair_names Hlen -Hreglen]. }
      rewrite -Hlen in Hi. destruct (lookup_lt_is_Some_2 _ _ Hi) as [y Hy].
      destruct (always_aborts f) eqn:Hstop.
      { destruct f; try discriminate. injection Hresult as <-.
        eapply pair_abort with (y := y); first by rewrite pair_names.
        have Hreglen : length rs = length zs by apply (Forall2_length contains).
        by rewrite pair_names Hlen -Hreglen. }
      destruct (passive f) eqn:Hpass.
      { eapply TyCall with (x := y) (Δ := env ys rows info);
          [by rewrite pair_names|done|by apply passive_operation|by eapply IH]. }
      destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
      destruct (allowed _ _) eqn:Hallow; last discriminate.
      destruct (scan_reader _ _ _ _ _ _ _ _ _) as [a|] eqn:Hrec in Hresult; last discriminate.
      injection Hresult as <-.
      eapply TyCall with (x := rec s)
        (Δ := env ys (rows_step receivers f s rows) (pair_effect mode profile f s info)).
      + rewrite pair_names. by eapply select_receiver.
      + by rewrite !pair_names.
      + by apply pair_call.
      + eapply weaken_inferred; first apply added_error.
        apply (IH ys (rows_step receivers f s rows) (pair_effect mode profile f s info)
          (hook_memory mode info f s mem) hs errs rs zs a);
          [done|by apply pair_counts| |done|done|done|done].
        apply memory_after_hook; [done|apply Hcounts].
    - rewrite -Hlen in Hscope. destruct (lookup_lt_is_Some_2 _ _ Hscope) as [y Hy].
      eapply sound_read; [exact Hvalid|done|done|exact Hy|exact Hresult|].
      intros Γ rows' changed saved measured reply Hnames _ _ Hop [= <-].
      eapply inferred_length; [by rewrite Hnames|exact Hop].
    - injection Hresult as <-. apply TyConstant. iIntros (w) "_". iPureIntro. by split.
    - destruct Hscope as [Hi Hnext]. rewrite -Hlen in Hi.
      destruct (lookup_lt_is_Some_2 _ _ Hi) as [y Hy].
      eapply sound_read; [exact Hvalid|done|done|exact Hy|exact Hresult|].
      intros Γ rows' changed saved measured reply Hnames Hsize Hsaved Hop Hr.
      eapply inferred_binding; [| |exact Hop|exact Hr|].
      + by rewrite Hnames.
      + by rewrite Hnames pair_names.
      + intros range a Ha z Hz.
        apply (IH ys rows' changed saved hs errs (range::rs) (z::zs) a);
          [done|done|done|done|by constructor|done|exact Ha].
    - destruct Hscope as [[_ Hyes] Hno]. destruct (rs !! i) as [test|] eqn:Htest; last discriminate.
      destruct (register_value _ _ _ _ Hregs Htest) as (z & Hz & Hrange).
      eapply inferred_choice; [exact Hz|exact Hrange| | |exact Hresult].
      + intros a Ha. by apply (IHyes ys rows info mem hs errs rs zs a).
      + intros b Hb. by apply (IHno ys rows info mem hs errs rs zs b).
    - destruct (rs !! i) as [test|] eqn:Htest; last discriminate.
      injection Hresult as <-. destruct (register_value _ _ _ _ Hregs Htest) as (z & Hz & Hrange).
      eapply TyReturnScalar; first exact Hz. by iIntros (w) "_".
    - destruct Hscope as [_ Hnext].
      destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
      eapply TyBindItem with (x := rec s)
        (D := λ y, env (y::ys) rows info) (P := λ y, at_index (pick rows s) n = Some y).
      + rewrite pair_names. by eapply select_receiver.
      + apply (pair_read limit). intros Hmiss. exact (read_fails _ _ _ _ _ (Hcounts s) Hmiss Hresult).
      + done.
      + intros y Hy. destruct (read_succeeds _ _ _ _ _ _ (Hcounts s) Hy Hresult)
          as (a & Ha & Hle).
        eapply weaken_inferred; first exact Hle.
        apply (IH (y::ys) rows info (save_read mem s n hs)
          (reload (pick mem s) n hs::hs) (false::errs) rs zs a);
          [|done| |by constructor|done|done|done].
        * apply (reload_valid _ _ (pick rows s)); [done|apply Hmem|done].
        * by apply save_valid.
    - destruct Hscope as [[Hi Hyes] Hno].
      have Hcaught : ∀ b, scan_reader mode profile reader info mem (fresh_hint hs::hs)
          (true::errs) rs no = Some b ->
          check_step (env (fault::ys) rows info) zs no b.
      { intros b Hb. apply (IHno (fault::ys) rows info mem (fresh_hint hs::hs)
          (true::errs) rs zs b);
          [by apply fresh_origin|done|by apply memory_push|by constructor|done|done|done]. }
      rewrite -Hlen in Hi. destruct (lookup_lt_is_Some_2 _ _ Hi) as [y Hy].
      destruct f as [f|s|op|f|op].
      + destruct (independent_hook f) eqn:Hfree.
        * eapply inferred_hook with (y := y) (Δ := env ys rows info);
            [by rewrite pair_names|done|by apply independent_action| |exact Hcaught|exact Hresult].
          intros a Ha. by apply (IHyes ys rows info mem hs errs rs zs a).
        * destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
          destruct (allowed _ _) eqn:Hallow; last discriminate.
          eapply inferred_hook with (y := rec s)
            (Δ := env ys (rows_step receivers f s rows) (pair_effect mode profile f s info));
            [rewrite pair_names; by eapply select_receiver|by rewrite !pair_names|
             by apply pair_action| |exact Hcaught|exact Hresult].
          intros a Ha. apply (IHyes ys (rows_step receivers f s rows) (pair_effect mode profile f s info)
            (hook_memory mode info f s mem) hs errs rs zs a);
            [done|by apply pair_counts| |done|done|done|done].
          apply memory_after_hook; [done|apply Hcounts].
      + destruct (hs !! i) as [h|] eqn:Hh; last discriminate.
        eapply guard_branches; [exact Hvalid|exact Hh|exact Hy| | |exact Hresult].
        * intros a Ha Href. apply (IHyes ys rows info mem (after_test s true h hs) errs rs zs a);
            [exact Href|done|done|done|exact Hregs| |exact Ha].
          by rewrite /after_test /refine_all length_fmap.
        * intros b Hb Href. apply (IHno (fault::ys) rows info mem (after_test s false h hs)
            (true::errs) rs zs b);
            [exact Href|done|by apply memory_push|by constructor|exact Hregs| |exact Hb].
          by rewrite /after_test /refine_all /= length_fmap.
      + destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
        destruct (kind s) eqn:Hfamily; try discriminate.
        eapply inferred_edit with (s := s);
          [rewrite pair_names; by eapply select_receiver|done|apply Hcounts| |exact Hcaught|exact Hresult].
        intros xs a Hedit Ha.
        apply (IHyes ys (change_one s xs rows) (edit_effect mode op s info)
          (edit_memory mode info op s mem) hs errs rs zs a);
          [done|by eapply edit_counts| |done|done|done|done].
        apply memory_after_edit; [done|apply Hcounts|done].
      + destruct (independent_hook f) eqn:Hfree.
        * eapply inferred_after_catch with (x := y) (Δ := env ys rows info);
            [by rewrite pair_names|done| | |exact Hcaught|exact Hcaught|exact Hresult].
          -- intros token. by apply independent_action.
          -- intros a Ha. by apply (IHyes ys rows info mem hs errs rs zs a).
        * destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
          destruct (allowed _ _) eqn:Hallow; last discriminate.
          eapply inferred_after_catch with (x := rec s)
            (Δ := env ys (rows_step receivers f s rows) (pair_effect mode profile f s info));
            [rewrite pair_names; by eapply select_receiver|by rewrite !pair_names|
             | | |exact Hcaught|exact Hresult].
          -- intros token. by apply pair_action.
          -- intros a Ha. apply (IHyes ys (rows_step receivers f s rows) (pair_effect mode profile f s info)
               (hook_memory mode info f s mem) hs errs rs zs a);
               [done|by apply pair_counts| |done|done|done|done].
             apply memory_after_hook; [done|apply Hcounts].
          -- intros b Hb. apply (IHno (fault::ys) (rows_step receivers f s rows)
               (pair_effect mode profile f s info) (hook_memory mode info f s mem)
               (fresh_hint hs::hs) (true::errs) rs zs b);
               [by apply fresh_origin|by apply pair_counts| |by constructor|done|done|done].
             apply memory_push. apply memory_after_hook; [done|apply Hcounts].
      + destruct (receiver_at hs i) as [s|] eqn:Hs; last discriminate.
        destruct (kind s) eqn:Hfamily; try discriminate.
        eapply TyTryCall with (x := rec s)
          (Δ := env ys (transfer_rows op s rows) (transfer_effect op mode s info))
          (D := λ e, env (e::ys) rows info) (N := True) (P := λ _, False);
          [rewrite pair_names; by eapply select_receiver|by rewrite !pair_names|
           done|by apply catch_transfer|done| |done].
        intros _. apply (IHyes ys (transfer_rows op s rows) (transfer_effect op mode s info)
          (transfer_memory op mode s info mem) hs errs rs zs r);
          [done|by apply transfer_counts|by apply transfer_memory_valid|done|done|done|done].
    - destruct (default false (errs !! i)) eqn:Hfault; last discriminate.
      injection Hresult as <-. eapply TyRaiseLocal with (e := fault).
      + rewrite pair_names. by eapply fault_index.
      + done.
      + by iIntros (w) "_ _".
      + by iIntros (w) "_".
  Qed.

  End Reading.

  Lemma ordinary_reader_correct :
    pair_reader_correct (invoke_length model) (ordinary_reader limit).
  Proof.
    intros ys rows info mem hs i y zs body visit r Hvalid Hcounts Hmem Hy Hr Hvisit.
    eapply (Hvisit _ rows info mem (read_length limit hs i info) r);
      [apply pair_names|done|done| |exact Hr].
    eapply typed_by_contract with (P := λ w, admits fault (read_length limit hs i info)
      (length_result (inspect_length limit fault w y))); first apply length_contract.
    - exact (pair_measure _ _ _ _ _ _ Hvalid Hcounts Hy).
    - iIntros (w out after Hresult Hstep) "Henv". apply size_exact in Hstep as [-> ->].
      destruct (inspect_length limit fault w y); by iFrame.
  Qed.

  Theorem scan_marked_sound body ys rows info mem hs errs rs zs r :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    memory_valid (ids ys) rows mem -> marks fault (ids ys) errs ->
    registers rs zs -> check_scope (length hs) (length rs) body = true ->
    scan_marked mode limit profile info mem hs errs rs body = Some r ->
    check (env ys rows info) zs body r.
  Proof. apply (scan_reader_sound _ _ ordinary_reader_correct). Qed.

  Corollary scan_pair_sound body ys rows info mem hs rs zs r :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    memory_valid (ids ys) rows mem ->
    registers rs zs -> check_scope (length hs) (length rs) body = true ->
    scan_pair mode limit profile info mem hs rs body = Some r ->
    check (env ys rows info) zs body r.
  Proof.
    intros Hvalid Hcounts Hmem Hregs Hscope Hinfer.
    apply (scan_marked_sound body ys rows info mem hs (replicate (length hs) false) rs zs r);
      [done|done|done| |done|done|done].
    rewrite -(hint_count _ _ _ Hvalid). apply no_catches.
  Qed.

  Corollary infer_pair_sound body ys rows info hs rs zs r :
    valid_hints receivers (ids ys) hs -> counts_match rows info ->
    registers rs zs -> check_scope (length hs) (length rs) body = true ->
    infer_pair mode limit profile info hs rs body = Some r ->
    check (env ys rows info) zs body r.
  Proof.
    intros Hvalid Hcounts Hregs Hscope Hinfer.
    apply (scan_pair_sound body ys rows info empty_memory hs rs zs r);
      [done|done|apply no_memory|done|done|done].
  Qed.

  Theorem analyze_pair_sound body rows info r :
    counts_match rows info ->
    analyze_pair mode limit profile info body = Some r ->
    check (env [] rows info) [] body r.
  Proof.
    intros Hcounts. rewrite /analyze_pair. destruct (check_scope _ _ _) eqn:Hscope;
      last discriminate.
    intros Hinfer. apply (infer_pair_sound body [] rows info initial_hints [] [] r);
      [by apply start_origins|done|constructor|done|done].
  Qed.
End Analysis.
