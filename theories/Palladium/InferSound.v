From Stdlib Require Import Bool ZArith Lia.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences
  Length Scalars Scope Refinement Analysis Infer AbstractCalls Unreachable.

Lemma register_value rs zs i test :
  registers rs zs -> rs !! i = Some test ->
  ∃ z, zs !! i = Some z ∧ contains test z.
Proof.
  intros Hall. induction Hall in i |- *; destruct i; simpl; try discriminate.
  - intros [= <-]. by eexists.
  - by apply IHHall.
Qed.

(* Consequence and scalar branching only depend on the inferred
   result interval. The runtime and callback language remain open. *)
Section Reports.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable fault : Id.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation post r := (observed (Σ := Σ) (W := W) (admits fault r)).
  Local Notation check := (typed_regs m γ δ heap extra).
  Implicit Types (Γ : environment Σ W Id) (zs : list Z).

  Lemma weaken_inferred Γ zs body a b :
    included a b -> check Γ zs body (post a) -> check Γ zs body (post b).
  Proof.
    intros Hle Hbody. eapply typed_post; first exact Hbody.
    iIntros (w out) "%Hout". iPureIntro. by eapply included_result.
  Qed.

  Lemma inferred_choice Γ zs i z range yes no a b r :
    zs !! i = Some z -> contains range z ->
    (∀ ra, a = Some ra -> check Γ zs yes (post ra)) ->
    (∀ rb, b = Some rb -> check Γ zs no (post rb)) ->
    choose range a b = Some r -> check Γ zs (IfZero i yes no) (post r).
  Proof.
    intros Hi Hrange Hyes Hno. have Htest := classify_sound _ _ Hrange.
    rewrite /choose. destruct (classify range).
    - intros Ha. eapply TyIfZero; [exact Hi| |congruence]. intros _. by apply Hyes.
    - intros Hb. eapply TyIfZero; [exact Hi|congruence|]. intros _. by apply Hno.
    - destruct a as [ra|], b as [rb|]; try discriminate. intros [= <-].
      destruct (covered_by_join ra rb) as [Hleft Hright].
      eapply TyIfZero; first exact Hi.
      + intros _. by apply (weaken_inferred _ _ _ _ _ Hleft), Hyes.
      + intros _. by apply (weaken_inferred _ _ _ _ _ Hright), Hno.
  Qed.

  (* A measured scalar has the same two uses for every runtime.
     A direct return forgets the rest of the environment. A binding
     passes the post-operation evidence to its continuation. *)
  Local Notation read Γ x Δ measured :=
    (operation_typed γ δ heap extra (size_action m) Γ x
      (bind_post m (λ _, Δ) (covers measured) (post measured))).

  Lemma inferred_length Γ x Δ measured zs i :
    names Γ !! i = Some x -> read Γ x Δ measured ->
    check Γ zs (ReturnLength i) (post measured).
  Proof.
    intros Hi Hop. eapply TyLength; first exact Hi.
    eapply operation_evidence; [exact Hop|done|].
    intros w [n|e]; [by iIntros "[$ _]"|done].
  Qed.

  Lemma bind_report Γ x Δ measured zs i next r :
    names Γ !! i = Some x -> names Δ = names Γ -> read Γ x Δ measured ->
    (∀ range, success measured = Some range ->
      ∀ z, contains range z -> check Δ (z::zs) next (post r)) ->
    (exceptional measured = true -> exceptional r = true) ->
    check Γ zs (BindLength i next) (post r).
  Proof.
    intros Hi Hnames Hop Hnext Herror.
    eapply TyBindLength with (x := x) (P := covers measured) (D := λ _, Δ).
    - done.
    - eapply operation_evidence; [exact Hop|done|].
      intros w [n|e]; first done. iIntros "[%He %Heq]". iPureIntro. by split; [apply Herror|].
    - done.
    - intros z. rewrite /covers. destruct (success _) as [range|] eqn:Hrange; last done.
      by apply (Hnext range).
  Qed.

  Lemma inferred_binding Γ x Δ measured zs i next visit r :
    names Γ !! i = Some x -> names Δ = names Γ -> read Γ x Δ measured ->
    continue_read measured visit = Some r ->
    (∀ range a, visit range = Some a ->
      ∀ z, contains range z -> check Δ (z::zs) next (post a)) ->
    check Γ zs (BindLength i next) (post r).
  Proof.
    intros Hi Hnames Hop Hr Hnext. unfold continue_read in Hr.
    eapply bind_report; [exact Hi|exact Hnames|exact Hop| |].
    - intros range Hrange z Hz. rewrite Hrange in Hr.
      destruct (visit range) as [a|] eqn:Ha; last discriminate.
      injection Hr as <-. eapply weaken_inferred; first apply added_error.
      by eapply Hnext.
    - destruct (success measured) as [range|] in Hr; last by injection Hr as <-.
      destruct (visit range) as [a|] in Hr; last discriminate.
      injection Hr as <-. simpl. by intros ->.
  Qed.

End Reports.

Section Typing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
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
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation context d xs info := (alias_context γ η x header d family xs info).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation check := (typed_regs model γ δ objects aux).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id) (zs : list Z)
    (info : facts) (r : report) (w : sequence_state Id) (d : nat) (items : list Id).

  Lemma weaken_report Γ zs body a b :
    included a b -> check Γ zs body (post a) -> check Γ zs body (post b).
  Proof. apply weaken_inferred. Qed.

  Lemma infer_branch Γ zs i z range yes no a b r :
    zs !! i = Some z -> contains range z ->
    (∀ ra, a = Some ra -> check Γ zs yes (post ra)) ->
    (∀ rb, b = Some rb -> check Γ zs no (post rb)) ->
    choose range a b = Some r -> check Γ zs (IfZero i yes no) (post r).
  Proof. apply inferred_choice. Qed.

  Lemma infer_read d items info w :
    predicts_count items (stored_count info) ->
    core w None -∗ evidence (context d items info) w -∗
    ⌜admits fault (measure limit info) (length_result (inspect_length limit fault w x))⌝.
  Proof.
    iIntros (Hcount) "Hw Henv". iEval (rewrite alias_permission) in "Henv".
    iDestruct "Henv" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iPureIntro. exact (measurement_sound limit fault w x header family items info
      Hvalid Hrow Hcount Hslot).
  Qed.

  Lemma infer_bind d items info zs i next r :
    (i < S d)%nat -> predicts_count items (stored_count info) ->
    (∀ range, success (measure limit info) = Some range ->
      ∀ z, contains range z -> check (context d items info) (z::zs) next (post r)) ->
    (exceptional (measure limit info) = true -> exceptional r = true) ->
    check (context d items info) zs (BindLength i next) (post r).
  Proof.
    intros Hi Hcount Hnext Herror.
    eapply bind_refinement with (x := x) (P := covers (measure limit info))
      (R := λ e, exceptional (measure limit info) = true ∧ e = fault).
    - by apply alias_index.
    - iIntros (w) "Hw Henv".
      iDestruct (infer_read d items info w Hcount with "Hw Henv") as %Hmeasured.
      iPureIntro. by destruct (length_result (inspect_length limit fault w x)).
    - iIntros (e w [He ->]) "_". iPureIntro. split; [by apply Herror|done].
    - intros z. rewrite /covers. destruct (success _) as [range|] eqn:Hrange; last done.
      by apply (Hnext range).
  Qed.

  Section Parametric.
    Variable methods : length_slot -> runtime_action (sequence_state Id) Id (length_value limit).
    Variable read : facts -> option (facts * report).
    Local Notation active := (runtime_layer model (hook_action fault) methods).
    Local Notation check_step := (typed_regs active γ δ objects aux).
    Local Notation step_post next r :=
      (bind_post active (λ _, next) (covers r) (post r)).

    (* Every permitted measurement borrows the current environment.
       On success it must return the new payload and method evidence
       together with a scalar in the reported interval. *)
    Definition read_correct :=
      ∀ d items info changed measured,
        predicts_count items (stored_count info) ->
        read info = Some (changed,measured) ->
        ∃ ys, predicts_count ys (stored_count changed) ∧
          operation_typed γ δ objects aux (size_action active) (context d items info) x
            (step_post (context d ys changed) measured).

    Lemma infer_abort_with d items info zs rs i next :
      (i < S d)%nat -> registers rs zs -> check_scope (S d) (length rs) next = true ->
      check_step (context d items info) zs (Call AbortCall i next) (post only_error).
    Proof.
      intros Hi Hregs Hscope. have Hx : names (context d items info) !! i = Some x by apply alias_index.
      eapply TyCall with (x := x) (Δ := unreachable (context d items info));
        [done|apply same_unreachable_names| |].
      - apply typed_by_update. iIntros (w) "Hx Hw _". iSplit.
        { iPureIntro. by exists (Raised fault), w. }
        iIntros (out after [-> ->]). iMod (raise_fault with "Hw") as "Hw". by iFrame.
      - eapply type_unreachable with (i := i) (x := x); [done|exact Hx|].
        have Hlen : length (names (context d items info)) = S d.
        { clear Hi Hx Hscope. induction d; first done. simpl. by rewrite IHd. }
        have Heq : length rs = length zs by apply (Forall2_length contains).
        by rewrite Hlen -Heq.
    Qed.

    (* A reader may split the incoming logical evidence. Each
       successful path must justify an actual operation on that path
       and recover the same object identities. This continuation is
       used for both a tail measurement and a bound scalar. *)
    Definition paths_correct (paths : read_step) :=
      ∀ d items info zs (body : code hook) visit r,
        predicts_count items (stored_count info) ->
        paths info visit = Some r ->
        (∀ Γ ys changed measured result,
          names Γ = names (context d items info) ->
          predicts_count ys (stored_count changed) ->
          operation_typed γ δ objects aux (size_action active) Γ x
            (step_post (context d ys changed) measured) ->
          visit changed measured = Some result ->
          check_step Γ zs body (post result)) ->
        check_step (context d items info) zs body (post r).

    Lemma one_path : read_correct -> paths_correct (one_read read).
    Proof.
      intros Hsound d items info zs body visit r Hcount Hread Hvisit.
      unfold one_read in Hread.
      destruct (read info) as [[changed measured]|] eqn:Hmeasure; last discriminate.
      destruct (Hsound d items info changed measured Hcount Hmeasure) as (ys & Hys & Hop).
      exact (Hvisit _ _ _ _ _ eq_refl Hys Hop Hread).
    Qed.

    (* Successful analysis synthesizes a derivation in the original
       typing judgment. The concrete identities of the elements are
       universally quantified and do not appear in the analyzer. *)
    Theorem infer_paths_sound paths (sound_paths : paths_correct paths) body d items info rs zs r :
      check_scope (S d) (length rs) body = true ->
      predicts_count items (stored_count info) ->
      registers rs zs ->
      infer_paths mode family paths info rs body = Some r ->
      check_step (context d items info) zs body (post r).
    Proof.
      induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
        i|i n next IH|f i yes IHyes no IHno|i] in d, items, info, rs, zs, r |- *;
        intros Hscope Hcount Hregs Hresult; simpl in Hscope, Hresult;
        rewrite ?andb_true_iff ?Nat.ltb_lt in Hscope; try discriminate.
      - destruct Hscope as [Hi Hnext]. eapply TyCopy with (x := x); first by apply alias_index.
        exact (IH (S d) items info rs zs r Hnext Hcount Hregs Hresult).
      - destruct Hscope as [Hi Hnext]. destruct (always_aborts f) eqn:Hstop.
        { destruct f; try discriminate. injection Hresult as <-. by eapply infer_abort_with. }
        destruct (allowed family f) eqn:Hallow; last discriminate.
        destruct (infer_paths _ _ _ _ _ _) as [a|] eqn:Hnext' in Hresult; last discriminate.
        injection Hresult as <-.
        eapply TyCall with (x := x) (Δ := context d (next_items f x items) (update_facts mode f info)).
        + by apply alias_index.
        + apply alias_identities.
        + exact (call_abstract limit fault γ η δ x header mode f d family items info a Hallow).
        + eapply weaken_inferred; first apply added_error.
          eapply IH; [exact Hnext|by apply update_count|exact Hregs|exact Hnext'].
      - eapply sound_paths; [exact Hcount|exact Hresult|].
        intros Γ ys changed measured result Hnames _ Hoperation [= <-].
        eapply inferred_length; [rewrite Hnames; by apply alias_index|exact Hoperation].
      - injection Hresult as <-. apply TyConstant. iIntros (w) "_". iPureIntro. split; apply Z.le_refl.
      - destruct Hscope as [Hi Hnext].
        eapply sound_paths; [exact Hcount|exact Hresult|].
        intros Γ ys changed measured result Hnames Hys Hoperation Hr.
        eapply inferred_binding; [| |exact Hoperation|exact Hr|].
        + rewrite Hnames. by apply alias_index.
        + rewrite Hnames. apply alias_identities.
        + intros range a Ha z Hz.
          apply (IH d ys changed (range::rs) (z::zs) a); [done|done|by constructor|exact Ha].
      - destruct Hscope as [[_ Hy] Hn]. destruct (rs !! i) as [test|] eqn:Htest; last discriminate.
        destruct (register_value _ _ _ _ Hregs Htest) as (z & Hz & Hrange).
        eapply inferred_choice; [exact Hz|exact Hrange| | |exact Hresult].
        + intros ra Ha. by apply (IHyes d items info rs zs ra).
        + intros rb Hb. by apply (IHno d items info rs zs rb).
      - destruct (rs !! i) as [test|] eqn:Htest; last discriminate.
        injection Hresult as <-. destruct (register_value _ _ _ _ Hregs Htest) as (z & Hz & Hrange).
        eapply TyReturnScalar; first exact Hz. by iIntros (w) "_".
    Qed.

    Lemma bind_after_read (sound_read : read_correct) d items info changed measured zs i next r :
      (i < S d)%nat -> predicts_count items (stored_count info) ->
      read info = Some (changed,measured) ->
      (∀ ys range, predicts_count ys (stored_count changed) -> success measured = Some range ->
        ∀ z, contains range z -> check_step (context d ys changed) (z::zs) next (post r)) ->
      (exceptional measured = true -> exceptional r = true) ->
      check_step (context d items info) zs (BindLength i next) (post r).
    Proof.
      intros Hi Hcount Hread Hnext Herror.
      destruct (sound_read d items info changed measured Hcount Hread) as (ys & Hys & Hop).
      eapply bind_report; [by apply alias_index|apply alias_identities|exact Hop| |done].
      intros range. by apply Hnext.
    Qed.

    Theorem infer_with_sound (sound_read : read_correct) body d items info rs zs r :
      check_scope (S d) (length rs) body = true ->
      predicts_count items (stored_count info) ->
      registers rs zs ->
      infer_with mode family read info rs body = Some r ->
      check_step (context d items info) zs body (post r).
    Proof. by apply (infer_paths_sound (one_read read) (one_path sound_read)). Qed.

  End Parametric.

  Lemma primitive_operation d items info :
    predicts_count items (stored_count info) ->
    operation_typed γ δ objects aux (size_action model) (context d items info) x
      (bind_post model (λ _, context d items info)
        (covers (measure limit info)) (post (measure limit info))).
  Proof.
    intros Hcount.
    eapply typed_by_contract with
      (P := λ w, admits fault (measure limit info) (length_result (inspect_length limit fault w x))).
    - apply length_contract.
    - intros w. by apply infer_read.
    - iIntros (w out after Hmeasured Hstep) "Henv". apply size_exact in Hstep as [-> ->].
      destruct (inspect_length limit fault w x); by iFrame.
  Qed.

  Lemma primitive_correct : read_correct (invoke_length model) (primitive_read limit).
  Proof.
    intros d items info changed measured Hcount [= <- <-]. exists items.
    split; first done. by apply primitive_operation.
  Qed.

  Lemma infer_abort d items info zs rs i next :
    (i < S d)%nat -> registers rs zs -> check_scope (S d) (length rs) next = true ->
    check (context d items info) zs (Call AbortCall i next) (post only_error).
  Proof. by apply (infer_abort_with (invoke_length model)). Qed.

  Theorem infer_sound body d items info rs zs r :
    check_scope (S d) (length rs) body = true ->
    predicts_count items (stored_count info) ->
    registers rs zs ->
    infer mode limit family info rs body = Some r ->
    check (context d items info) zs body (post r).
  Proof. by apply (infer_with_sound _ _ primitive_correct). Qed.

  Corollary analyze_sound items info body r :
    predicts_count items (stored_count info) ->
    analyze mode limit family info body = Some r ->
    typed model γ δ objects aux (initial γ η x header family items (known_slot info))
      body (post r).
  Proof.
    intros Hcount. rewrite /analyze /analyze_with /analyze_paths.
    destruct (check_scope _ _ _) eqn:Hscope; last discriminate.
    intros Hr. exact (infer_sound body 0 items info [] [] r Hscope Hcount ltac:(constructor) Hr).
  Qed.
End Typing.
