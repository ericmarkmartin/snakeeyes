From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Conversion Integral IndexedInteger
  IndexedResult IndexedProjection.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods LengthConversion
  Publication Loan RootedOperation RootedTest ObjectCall Realization RealizeEffects
  UnaryRefinement.
Require SnakeEyes.Iris.Conversion.

Section Bindings.
  Context {Σ : gFunctors} {O E : Type}.
  Local Notation result := (api_result O E).
  Local Notation item := (O * Z)%type.
  Variable acquire : binding Σ O (api_result item E).
  Variable probe : binding Σ O bool.
  Variable copy : binding Σ item result.
  Variable render : binding Σ (item * Z) result.
  Variable fail : binding Σ Z result.
  Variable drop : binding Σ O unit.

  Definition disposing (entry : binding Σ item result) :=
    cleanup_binding entry (reindex_binding drop fst).
  Definition normalizer :=
    branch (reindex_binding probe (@fst O Z)) (pure_binding fst) (disposing copy).
  Definition index_entry := chain_binding acquire normalizer.

  Definition writer (b : Z) := disposing (reindex_binding render (λ r, (r,b))).
  Definition base_entry : binding Σ item result :=
    dependent_binding (λ a : item,
      if bool_decide (valid_base a.2)
      then chain_binding (reindex_binding acquire fst) (writer a.2)
      else reindex_binding fail snd).

  Lemma realize_index :
    realizable acquire -> realizable probe -> realizable copy -> realizable drop ->
    realizable index_entry.
  Proof.
    intros Ha Hp Hc Hd. apply realize_chain; first done. apply realize_branch.
    - by apply realize_reindex.
    - apply realize_pure.
    - apply realize_cleanup; first done. by apply realize_reindex.
  Qed.

  Lemma realize_base :
    realizable acquire -> realizable render -> realizable fail -> realizable drop ->
    realizable base_entry.
  Proof.
    intros Ha Hr Hf Hd [x b] Φ. unfold base_entry.
    cbn [dependent_binding run snd]. destruct (bool_decide (valid_base b)).
    - apply realize_chain; first by apply realize_reindex.
      apply realize_cleanup; by apply realize_reindex.
    - by apply realize_reindex.
  Qed.
End Bindings.

Section Implementation.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation item := (O * Z)%type.
  Local Notation ints := (base m).
  Local Notation held := (hold_index hold).
  Local Notation live := (success_refs hold).
  Local Notation acquire_spec := (acquire_index_spec runtime hold (index m)).
  Local Notation drop_spec := (drop_value_spec runtime hold (release m)).

  (* The integer service is only run for a live integer with the stated
     payload. On success it returns another root. In particular the
     caller can release the temporary while retaining that root. *)
  Definition worker_spec (valid : W -> item -> Prop) (action : item -> effect W O E)
      (entry : binding Σ item result) : iProp Σ :=
    (□ ∀ r w, ⌜integer_payload ints w r.1 = Some r.2⌝ -∗ ⌜valid w r⌝ -∗
      held r -∗ runtime w None -∗ run_effect runtime entry r (action r) w
        (λ out _, held r ∗ live out))%I.

  Definition probe_spec (probe : binding Σ O bool) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run probe x (λ b,
      ⌜b = true ↔ exact_integer ints w x⌝ ∗ hold x ∗ runtime w None))%I.
  Definition copy_spec := worker_spec (λ w r, ¬exact_integer ints w r.1)
    (λ r, construct ints MakeInt r.2).
  Definition render_spec (entry : binding Σ (item * Z) result) : iProp Σ :=
    (□ ∀ b, worker_spec (λ _ _, valid_base b) (λ r, format f r.1 b r.2)
      (reindex_binding entry (λ r, (r,b))))%I.
  Definition invalid_spec (entry : binding Σ Z result) : iProp Σ :=
    (□ ∀ b w, ⌜¬valid_base b⌝ -∗ runtime w None -∗
      run_effect runtime entry b (reject (bad_radix f b)) w (λ out _, live out))%I.

  Lemma run_dispose valid action entry drop r w :
    integer_payload ints w r.1 = Some r.2 -> valid w r ->
    worker_spec valid action entry -∗ drop_spec drop -∗ held r -∗ runtime w None -∗
    run_effect runtime (disposing drop entry) r (cleanup (release m) r.1 (action r)) w
      (λ out _, live out).
  Proof.
    iIntros (Hn Hvalid) "#Hwork #Hdrop Hr Hw".
    iApply (run_cleanup runtime entry (reindex_binding drop fst) r (action r)
      (λ r, release m r.1) w _ _ with "(Hwork [//] [//] Hr Hw)").
    iIntros (out mid _) "[Hr Hout] Hw".
    iApply (run_wand drop with "(Hdrop Hr Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hd) "Hw". iExists after. by iFrame.
  Qed.

  Lemma run_normalizer probe copy drop r w :
    integer_payload ints w r.1 = Some r.2 ->
    probe_spec probe -∗ copy_spec copy -∗ drop_spec drop -∗ held r -∗ runtime w None -∗
    run_effect runtime (normalizer probe copy drop) r (normalize m r) w (λ out _, live out).
  Proof.
    iIntros (Hn) "#Hprobe #Hcopy #Hdrop Hr Hw".
    iApply (run_wand probe with "(Hprobe Hr Hw)"). iIntros (b) "(%Hb & Hr & Hw)".
    destruct b.
    - iExists w. iFrame. iPureIntro. left. split; last done. by apply Hb.
    - have Hsub : ¬exact_integer ints w r.1 by intros H; apply Hb in H.
      iPoseProof (run_dispose (λ w r, ¬exact_integer ints w r.1)
        (λ r, construct ints MakeInt r.2) copy drop r w Hn Hsub with "Hcopy Hdrop Hr Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hcopy) "[Hout Hw]". iExists after. iFrame.
      iPureIntro. by right.
  Qed.

  Theorem implement_index acquire probe copy drop :
    acquired_payload m ->
    acquire_spec acquire -∗ probe_spec probe -∗ copy_spec copy -∗ drop_spec drop -∗
    rooted_operation runtime hold (public_index m) (index_entry acquire probe copy drop).
  Proof.
    intros Ha. iIntros "#Hacquire #Hprobe #Hcopy #Hdrop !>" (x w) "Hx Hw".
    iApply (run_chain runtime acquire (normalizer probe copy drop) x (index m x)
      (normalize m) w _ _ with "(Hacquire Hx Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([tmp n] mid Hi) "[Hx Hr] Hw". iApply (run_effect_frame with "Hx").
      by iApply (run_normalizer probe copy drop (tmp,n) mid (Ha _ _ _ _ _ Hi)
        with "Hprobe Hcopy Hdrop Hr Hw").
  Qed.

  Definition base_action (a : item) := to_base m f a.1 a.2.

  Theorem implement_base acquire render fail drop :
    acquired_payload m ->
    acquire_spec acquire -∗ render_spec render -∗ invalid_spec fail -∗ drop_spec drop -∗
    loan_operation runtime held hold base_action (base_entry acquire render fail drop).
  Proof.
    intros Ha. iIntros "#Hacquire #Hrender #Hfail #Hdrop !>" ([x b] w) "Hx Hw".
    unfold base_action, to_base, base_entry, run_effect. cbn [snd fst dependent_binding run].
    destruct (bool_decide (valid_base b)) eqn:Hb.
    - apply bool_decide_eq_true in Hb.
      iApply (run_chain runtime (reindex_binding acquire fst) (writer render drop b)
        (x,b) (index m x) (consume m f b) w _ _ with "(Hacquire Hx Hw)").
      + by iIntros (e mid _) "[$ _]".
      + iIntros ([tmp n] mid Hi) "[Hx Hr] Hw". iApply (run_effect_frame with "Hx").
        iSpecialize ("Hrender" $! b).
        by iApply (run_dispose (λ _ _, valid_base b) (λ r, format f r.1 b r.2)
          (reindex_binding render (λ r, (r,b))) drop (tmp,n) mid (Ha _ _ _ _ _ Hi) Hb
          with "Hrender Hdrop Hr Hw").
    - apply bool_decide_eq_false in Hb.
      iApply (run_effect_frame with "Hx"). by iApply ("Hfail" $! b w with "[//] Hw").
  Qed.
End Implementation.

Section Interface.
  Context {Σ : gFunctors} {W O E H I : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable radix : I -> Z -> Prop.
  Local Notation result := (api_result O E).

  Definition index_spec := unary_spec runtime receiver (public_index m).
  Definition base_spec (entry : binding Σ (H * I) result) : iProp Σ :=
    (□ ∀ p i b x w, ⌜radix i b⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry (p,i) (to_base m f x b) w (λ _ _, receiver p x))%I.

  Definition inputs (p : H * I) (a : O * Z) : iProp Σ :=
    receiver p.1 a.1 ∗ ⌜radix p.2 a.2⌝.

  Lemma base_as_unary entry :
    base_spec entry ⊣⊢ unary_spec runtime inputs (base_action m f) entry.
  Proof.
    iSplit.
    - iIntros "#H !>" ([p i] [x b] w) "[Hp %Hi] Hw".
      iApply (run_effect_wand with "(H [//] Hp Hw)"). by iIntros (out after _) "$".
    - iIntros "#H !>" (p i b x w Hi) "Hp Hw".
      iPoseProof ("H" $! (p,i) (x,b) w with "[Hp] Hw") as "Hrun"; first by iFrame.
      iApply (run_effect_wand with "Hrun"). by iIntros (out after _) "[$ _]".
  Qed.

  Variable old : conversion_model W O E.

  Lemma project_index_spec entry :
    acquired_payload m -> preserves_copy m -> (∀ x w, projects_index m old x w) ->
    index_spec entry -∗ Iris.Conversion.conversion_spec old runtime receiver AsIndex entry.
  Proof.
    intros Ha Hs Hproj.
    apply unary_refines. intros x w. by apply project_index.
  Qed.

  Lemma project_base_spec entry :
    preserves_text m f -> (∀ x b w, projects_base m f old x b w) ->
    base_spec entry -∗ Iris.Conversion.base_spec old runtime receiver radix entry.
  Proof.
    intros Hs Hproj. iIntros "#H !>" (p i b x w Hi) "Hp Hw".
    iApply (run_wand with "(H [//] Hp Hw)"). iIntros (out) "Hnext".
    iDestruct "Hnext" as (after Hrun) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. exact (project_base m f old x b w Hs (Hproj x b w) out after Hrun).
  Qed.

  Context {V A : Type}.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option A -> Prop.
  Variable owns : A -> O -> iProp Σ.
  Variable publish : binding Σ result V.

  Theorem publish_index resolve entry :
    loan_spec runtime receiver hold resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    rooted_operation runtime hold (public_index m) entry -∗
    index_spec (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof. apply (publish_loan runtime receiver hold hold). Qed.

  Theorem publish_base resolve entry :
    loan_spec runtime inputs (hold_index hold) resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    loan_operation runtime (hold_index hold) hold (base_action m f) entry -∗
    base_spec (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof.
    rewrite base_as_unary.
    apply (publish_loan runtime inputs (hold_index hold) hold).
  Qed.
End Interface.
