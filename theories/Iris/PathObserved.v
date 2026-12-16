From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit CleanupTrace ParseUnits
  PathConversion PathGraph PathCodec PathTuple PathSchedule PathWatch.
From SnakeEyes.Iris Require Import Contract Ownership Realization RealizeEffects GraphBootstrap
  GraphEdit ParseUnits ParseConverters ConverterVisits PathConversion PathSlot PathCell
  PathDispatch PathEncoding PathGraph PathCases PathTuple PathLoans PathWatch
  CellSample PathUnwind TupleLoans BindingScope.

Definition sample := observation scene nat nat gname.

Section Cleanup.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_varG Σ (option nat), !ghost_varG Σ (list sample)}.
  Variable γ : object_names.
  Variables η χ p q r : gname.
  Local Notation state := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation ps := (addresses p q r).
  Local Notation drop := (drop_from (core γ η)).
  Local Notation standard := (PathCases.convert γ η).
  Local Notation loan := (receive γ).
  Local Notation mem := (observed state ps χ).

  Definition operation k := convert_entry model k state (core γ η) (codec γ η k).
  Definition callback k := observing state ps χ drop (operation k).
  Definition worker := tuple_binding (visit_path (O:=nat) (E:=nat) callback)
    (undo_path None callback) (begin γ η).

  Lemma available : realizable worker.
  Proof.
    apply realize_paths; last apply GraphEdit.realize_edit.
    intros k. apply observing_available.
    - apply realize_reindex. by destruct (core_available γ η) as (_ & _ & _ & Hd & _).
    - exact (realize_convert model k state (core γ η) (codec γ η k) (core_available γ η)
        (GraphAnswer.realize_answer γ heap η (λ a : nat * Text.text, work k a.2))).
  Qed.

  Lemma drops_ok : ⊢ drops state drop hold free.
  Proof.
    iPoseProof (drop_ok γ η) as "#Hdrop". iIntros "!>" (ptr x err w) "Hx Hw".
    iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H".
    iDestruct "H" as (after H) "Hw". change (after = free x err w) in H. by subst.
  Qed.

  Lemma run_cleanup raw a b c past :
    hold escaped_bytes -∗ hold new_text -∗
    mem (Some value_error) (View (failed raw) (first c) past) -∗
    rollback (undo_path None callback) (Runtime.PathWatch.destinations p q r a b c) steps
      (mem (Some value_error) (View (final Rollback (mode_of raw)) (last c)
        (past ++ readings p q c raw))).
  Proof.
    iIntros "Hfirst Hsecond Hv".
    iPoseProof (run_undo state ps χ drop operation hold free
      (Runtime.PathWatch.destinations p q r a b c) steps 0 value_error
      (View (failed raw) (first c) past) (ready_queue p q r a b c)
      with "[] [Hfirst Hsecond] Hv") as "H".
    { iApply drops_ok. }
    { rewrite /registered /steps /=. by iFrame. }
    by iEval (rewrite replay_queue) in "H".
  Qed.

  Local Notation ds := (Runtime.PathWatch.destinations p q r).
  Local Notation hs := (Some <$> Runtime.PathWatch.arguments).
  Local Notation held := (loans loan hs Runtime.PathWatch.arguments).
  Definition result raw c past :=
    mem (Some value_error) (View (final Rollback (mode_of raw)) (last c)
      (past ++ readings p q c raw)).

  Lemma run_converters raw a b c past :
    held -∗ cell p a -∗ cell q b -∗ cell r c -∗ ghost_var χ 1 past -∗
    state (start (mode_of raw)) None -∗
    run (convert_binding (visit_path callback) (undo_path None callback)) (ds a b c,hs)
      (λ out, ⌜out = PathSchedule.result Rollback (mode_of raw)⌝ ∗ held ∗ result raw c past).
  Proof.
    iIntros "Hloan Hp Hq Hr Hlog Hw".
    iPoseProof (run_walk units state loan (slot γ η) (visit_path standard)
      (undo_path None standard) directions (ds a b c) hs Runtime.PathWatch.arguments
      (start (mode_of raw)) eq_refl (Nat.le_refl 3) with "[] Hloan [Hp Hq Hr] Hw") as "Hwalk".
    { iApply path_visits. }
    { iSplitL "Hp"; first by iSplitL ""; [iApply callback_ok|].
      iSplitL "Hq"; first by iSplitL ""; [iApply callback_ok|].
      iSplitL "Hr"; last done. by iSplitL ""; [iApply callback_ok|]. }
    iEval (rewrite /PathCases.convert /PathCell.entry
      -(walk_ordinary state ps χ drop operation (ds a b c) Runtime.PathWatch.arguments)) in "Hwalk".
    iApply (walk_wand with "Hwalk"). iIntros (trace out) "H".
    iDestruct "H" as (after Hscan) "(Hloan & Hslots & Hw)".
    apply scan_failure in Hscan as (-> & -> & ->).
    iDestruct "Hslots" as "([[_ [Hp Hx]] _] & [[_ [Hq Hy]] _] & [[_ Hr] _] & _)".
    iPoseProof (run_cleanup raw a b c past with "Hx Hy [Hw Hp Hq Hr Hlog]") as "H".
    { rewrite /observed /cells. iFrame "Hw Hlog". iSplitL "Hp"; first done.
      iSplitL "Hq"; first done. by iSplitL "Hr". }
    iApply (rollback_wand with "H"). iIntros "H".
    iSplit; first by iPureIntro; destruct raw. by iFrame.
  Qed.

  Lemma header raw a b c :
    prepare (Some triple_args,format Rollback,ds a b c) (start (mode_of raw)) None =
    (Returned hs,start (mode_of raw),None).
  Proof. by destruct raw; vm_compute. Qed.

  (* Lend the tuple's three positions, including two occurrences of
     the same object. Only the outer tuple root belongs to our caller. *)
  Theorem run_observed raw a b c past :
    hold triple_args -∗ cell p a -∗ cell q b -∗ cell r c -∗ ghost_var χ 1 past -∗
    state (start (mode_of raw)) None -∗
    run (scoped worker) (Some triple_args,format Rollback,ds a b c)
      (λ out, ⌜out = PathSchedule.result Rollback (mode_of raw)⌝ ∗
        hold triple_args ∗ result raw c past).
  Proof.
    iIntros "Ht Hp Hq Hr Hlog Hw". iPoseProof (pins γ η) as "#Hopen".
    iMod ("Hopen" $! (Some triple_args) triple_args (start (mode_of raw))
      with "[Ht] Hw") as "([Ht Hi] & Hw & Hclose)"; first by iFrame.
    iModIntro.
    iApply (run_edit γ heap η prepare (λ _,None) (λ _,None)
      (Some triple_args,format Rollback,ds a b c) (start (mode_of raw)) None _
      with "Hw []"); [by rewrite header; apply SameGraph|by rewrite header|done|done|].
    rewrite header. iIntros "Hw _".
    iEval (rewrite loans_exact) in "Hi".
    iPoseProof (run_converters raw a b c past with "Hi Hp Hq Hr Hlog Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(%Hout & Hi & Hw & Hcells & Hlog)".
    iMod ("Hclose" with "[Ht Hi] Hw") as "[[_ Ht] Hw]".
    { iFrame "Ht". by rewrite loans_exact. }
    iModIntro. iSplit; first by iPureIntro. rewrite /result /observed. by iFrame.
  Qed.
End Cleanup.

Section Example.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_varG Σ (option nat), !ghost_varG Σ (list sample)}.

  (* Both observations come from exclusive cells. The first sees
     two pointers, the second sees the first cleared, and neither
     release changes the third cell or consumes the value error. *)
  Theorem recorded_cleanup raw c :
    ⊢ |==> ∃ γ η χ p q r, root γ triple_args ∗
      cleared p ∗ cleared q ∗ cell r c ∗
      ghost_var χ 1 (readings p q c raw) ∗
      edit_state γ heap η (final Rollback (mode_of raw)) (Some value_error).
  Proof.
    iMod (bootstrap_graph (heap (start (mode_of raw))) {[+ triple_args +]} (closed _))
      as (γ) "(Hs & _ & Ht)".
    { intros x H. apply gmultiset_elem_of_singleton in H as ->.
      apply constant_live, list_elem_of_In. vm_compute.
      repeat first [left; reflexivity | right]. }
    iEval (rewrite big_sepMS_singleton) in "Ht".
    iMod (ghost_var_alloc (start (mode_of raw),@None nat)) as (η) "Hv".
    iMod (ghost_var_alloc ([] : list sample)) as (χ) "Hlog".
    iMod (ghost_var_alloc (@None nat)) as (p) "Hp".
    iMod (ghost_var_alloc (@None nat)) as (q) "Hq".
    iMod (ghost_var_alloc c) as (r) "Hr".
    iPoseProof (run_observed γ η χ p q r raw None None c []
      with "Ht Hp Hq Hr Hlog [Hs Hv]") as "H"; first by iFrame.
    iMod (realize_scoped _ (available γ η χ p q r) _ _ with "H") as (out)
      "(_ & Ht & Hw & Hcells & Hlog)".
    iDestruct "Hcells" as "(Hp & Hq & Hr & _)".
    iModIntro. iExists γ,η,χ,p,q,r. by iFrame.
  Qed.
End Example.
