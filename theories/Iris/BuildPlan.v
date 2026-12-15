From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed BuildValue BuildGroup BuildMap BuildPlan.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain BuildGroup BuildMap
  ObjectCall Publication.

Section Assemble.
  Context {Σ : gFunctors} {A W O E R : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable arrays : array_kind -> sequence W O E R.
  Variable maps : mapping W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable raised : E -> iProp Σ.
  Variable private : array_kind -> R -> nat -> iProp Σ.
  Variable svc : services Σ O E.
  Variable seq : array_kind -> entries Σ O E R.
  Variable dict : dict_entries Σ O E.
  Variable singleton : program Σ (api_result O E).
  Local Notation task := (job Σ W O E).
  Variable leaf : A -> task.

  Definition none : task := Job (succeed (none_value m)) singleton emp.

  Definition build b (jobs : list task) : task :=
    match b with
    | TupleGroup => BuildGroup.grouped m replace (arrays TuplePayload) svc (seq TuplePayload) jobs
    | ListGroup => BuildGroup.grouped m replace (arrays ListPayload) svc (seq ListPayload) jobs
    | DictGroup => BuildMap.grouped m replace maps svc dict jobs
    end.

  Definition services_spec :=
    (BuildDrain.spec m replace runtime hold raised svc ∗
     (∀ k, BuildGroup.spec (arrays k) runtime hold (private k) (seq k)) ∗
     BuildMap.spec maps runtime hold dict)%I.

  Lemma prepare b jobs :
    services_spec -∗ prepared runtime hold jobs -∗ ready runtime hold (build b jobs).
  Proof.
    iIntros "(Hsvc & Hseq & Hdict) Hjobs".
    destruct b.
    - iApply (prepare_group m replace (arrays TuplePayload) runtime hold raised
        (private TuplePayload) svc (seq TuplePayload) with "Hsvc [Hseq] Hjobs").
      by iApply "Hseq".
    - iApply (prepare_group m replace (arrays ListPayload) runtime hold raised
        (private ListPayload) svc (seq ListPayload) with "Hsvc [Hseq] Hjobs").
      by iApply "Hseq".
    - by iApply (prepare_dict m replace maps runtime hold raised svc dict with "Hsvc Hdict Hjobs").
  Qed.

  Lemma action_build b jobs :
    action (build b jobs) = assemble m replace arrays maps b (action <$> jobs).
  Proof. by destruct b. Qed.

  Lemma returns_build b jobs : returns (build b jobs) = returned jobs.
  Proof. by destruct b. Qed.

  Lemma prepare_tree p :
    □ services_spec -∗ prepared runtime hold (leaf <$> leaves p) -∗
    prepared runtime hold (emit leaf build p).
  Proof.
    iIntros "#H". iInduction p as [|a more|b inside more] "IH"; iIntros "Hjobs".
    - done.
    - iDestruct "Hjobs" as "[Ha Hmore]". iSplitL "Ha"; first done.
      by iApply "IH".
    - iEval (rewrite /= fmap_app /prepared big_sepL_app) in "Hjobs".
      iDestruct "Hjobs" as "[Hin Hmore]". rewrite /= prepared_cons.
      iSplitL "Hin".
      + iApply (prepare with "H"). by iApply "IH".
      + by iApply "IH1".
  Qed.

  Lemma returns_tree p :
    returned (emit leaf build p) ⊣⊢ returned (leaf <$> leaves p).
  Proof.
    induction p as [|a more IH|b inside IHin more IH]; first done.
    - by rewrite /= !returned_cons IH.
    - rewrite /= returned_cons returns_build IHin IH fmap_app.
      by rewrite /returned big_sepL_app.
  Qed.

  Definition assemble_top (jobs : list task) :=
    match jobs with
    | [] => none
    | [j] => j
    | _ => build TupleGroup jobs
    end.

  Definition compiled p := assemble_top (emit leaf build p).

  Theorem semantics p :
    action (compiled p) = evaluate m replace arrays maps (λ a, action (leaf a)) p.
  Proof.
    rewrite /compiled /evaluate -(emit_map leaf build action _ p action_build).
    by destruct (emit leaf build p) as [|j [|j' more]].
  Qed.

  Theorem resources p : returns (compiled p) ⊣⊢ returned (leaf <$> leaves p).
  Proof.
    rewrite /compiled -returns_tree. destruct (emit leaf build p) as [|j [|k more]].
    - by rewrite /= /returned /=.
    - by rewrite /= /returned /= right_id.
    - done.
  Qed.

  Theorem prepare_if_empty p :
    □ services_spec -∗ (⌜p = EndPlan⌝ -∗ ready runtime hold none) -∗
    prepared runtime hold (leaf <$> leaves p) -∗ ready runtime hold (compiled p).
  Proof.
    iIntros "#H Hnone Hjobs". iPoseProof (prepare_tree p with "H Hjobs") as "Htree".
    rewrite /compiled.
    destruct (emit leaf build p) as [|j [|k more]] eqn:Hemit.
    - iApply "Hnone". iPureIntro. by destruct p.
    - by iDestruct "Htree" as "[$ _]".
    - by iApply (prepare with "H Htree").
  Qed.

  Theorem prepare_plan p :
    □ services_spec -∗ ready runtime hold none -∗
    prepared runtime hold (leaf <$> leaves p) -∗ ready runtime hold (compiled p).
  Proof.
    iIntros "#H Hnone Hjobs". iApply (prepare_if_empty p with "H [Hnone] Hjobs").
    by iIntros "_".
  Qed.

  Theorem run_plan {V H} denotes (owns : H -> O -> iProp Σ)
      (to_value : binding Σ (api_result O E) V) p w :
    □ services_spec -∗ ready runtime hold none -∗
    publication_spec runtime hold denotes owns to_value -∗
    prepared runtime hold (leaf <$> leaves p) -∗ runtime w None -∗
    run_effect runtime
      (owned_binding denotes owns (publish_binding (code (compiled p)) to_value)) tt
      (evaluate m replace arrays maps (λ a, action (leaf a)) p) w
      (λ _ _, returned (leaf <$> leaves p)).
  Proof.
    iIntros "#Hsvc Hnone Hpub Hjobs Hw".
    iPoseProof (prepare_plan p with "Hsvc Hnone Hjobs") as "H".
    iPoseProof (BuildJob.publish runtime hold denotes owns to_value (compiled p) w
      with "Hpub H Hw") as "Hrun".
    rewrite -semantics. iApply (run_effect_wand with "Hrun").
    iIntros (out after _) "Hr". by rewrite -resources.
  Qed.

  Local Notation step := (program Σ (api_result O E)).

  Definition block_code b (children : list step) : step :=
    match b with
    | TupleGroup => group_ops svc (seq TuplePayload) children
    | ListGroup => group_ops svc (seq ListPayload) children
    | DictGroup => dict_ops svc dict children
    end.

  Definition schedule (children : list step) : step :=
    match children with
    | [] => singleton
    | [one] => one
    | _ => group_ops svc (seq TuplePayload) children
    end.

  Lemma code_build b jobs :
    code (build b jobs) = block_code b (code <$> jobs).
  Proof. by destruct b. Qed.

  (* Logical relations, root predicates and callback postconditions
     are erased before any operation runs. *)
  Theorem erase_jobs p :
    code (compiled p) = schedule (emit (λ a, code (leaf a)) block_code p).
  Proof.
    rewrite /compiled -(emit_map leaf build code _ p code_build).
    by destruct (emit leaf build p) as [|j [|k more]].
  Qed.

  Definition machine {D} (convert : D -> step) :=
    dispatch (λ p, schedule (emit convert block_code p)).

  Theorem erase_plan {D} (erase : A -> D) (convert : D -> step) p :
    (∀ a, code (leaf a) = convert (erase a)) ->
    ∀ Φ, run (code (compiled p)) tt Φ = run (machine convert) (transform erase p) Φ.
  Proof.
    intros He Φ. rewrite erase_jobs /machine /= emit_transform.
    have H : emit (λ a, code (leaf a)) block_code p =
        emit (λ a, convert (erase a)) block_code p.
    { induction p as [|a more IH|b inside HI more IH]; first done.
      - by rewrite /= He IH.
      - by rewrite /= HI IH. }
    by rewrite H.
  Qed.
End Assemble.
