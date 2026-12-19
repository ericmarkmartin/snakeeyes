From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Errors ExceptionFields TraceAssignment
  ContextEdge CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase RegisteredContext
  Realization StorageRead Loan Bind RealizeBind ExceptionFields.
Require SnakeEyes.Iris.ExceptionSlot SnakeEyes.Iris.BorrowedSlot.

(* The receiver and nullable argument use the same handle type.
   An argument token stays with the caller on all four paths. *)
Section Assignment.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable check : W -> Id -> bool.
  Variable write : W -> option Id -> W.
  Variable drop : binding Σ Id unit.
  Variable diagnose : binding Σ trace_error (api_result unit Id).
  Local Notation src := (owner site).
  Local Notation slot := (ExceptionSlot.value site m Trace).
  Local Notation state := (storage γ η site slot).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation release := (ExceptionSlot.release_spec γ η site m Trace drop).
  Local Notation assign := (BorrowedSlot.assign γ η site m Trace write drop).
  Local Notation eligible w := (instance_of (view m) w src = Some src).
  Local Notation outcome := (api_result unit Id).

  Definition commits := ∀ w input v,eligible w -> classify m check w input = Store v ->
    commit m Trace src v w (write w v).

  (* A failed diagnostic may itself allocate, fail or run callbacks.
     The relation records the actual exception and resulting world. *)
  Definition diagnostic :=
    (□ ∀ why w rs,state w rs None -∗ run diagnose why (λ out,
      ∃ ex t,⌜out = Raised ex ∧ bad_trace m why w ex t⌝ ∗ state t rs (Some ex)))%I.

  Definition body (op : action Id) : program Σ outcome :=
    match op with
    | Reject why => invoke diagnose why finish
    | Store v => invoke assign v (λ _,finish (Returned tt))
    end.
  Definition project w (p : option Id * option Id) :=
    if bool_decide (p.1 = Some src) then Some (classify m check w p.2) else None.
  Definition inspect := storage_read (λ w rs,state w rs None) project.
  Definition entry := loan_binding inspect (dispatch body).

  Lemma realize : realizable drop -> realizable diagnose -> realizable entry.
  Proof.
    intros Hdrop Hbad. apply realize_loan; first apply realize_storage_read.
    apply realize_dispatch. intros [why|v]; simpl.
    - apply realize_invoke; first done. intros. apply realize_finish.
    - apply realize_invoke; first by apply BorrowedSlot.realize.
      intros. apply realize_finish.
  Qed.

  Theorem run_assignment w rs input :
    accurate m check -> commits -> eligible w ->
    release -∗ diagnostic -∗ held input -∗ state w rs None -∗
    run entry (Some src,input) (λ out,held input ∗
      ∃ t,⌜set_trace m src w input out t⌝ ∗ state t rs (pending_error out))%I.
  Proof.
    iIntros (Hcheck Hcommit Hok) "Hrelease Hdiag Hi Hw".
    iApply (run_storage_read _ project w rs (Some src,input) (classify m check w input)
      with "Hw"); first by rewrite /project bool_decide_true.
    iIntros "Hw". remember (classify m check w input) as op eqn:Hop.
    have Hstep : ∀ out t,execute m src w op out t -> set_trace m src w input out t.
    { intros out t Hexec. apply (classify_exact _ _ _ _ _ _ _ Hcheck). by rewrite -Hop. }
    destruct op as [why|v].
    - iPoseProof ("Hdiag" $! why w rs with "Hw") as "H".
      iApply (run_wand diagnose with "H"). iIntros (out) "H".
      iDestruct "H" as (ex t [-> Hbad]) "Hw". iFrame "Hi". iExists t. iFrame.
      iPureIntro. apply Hstep. by exists ex.
    - have Hselected : ∀ x,v = Some x -> input = Some x.
      { intros x ->. by apply (selected m check w). }
      iPoseProof (BorrowedSlot.run_assign γ η site m Trace write drop input w rs None v
        Hselected (Hcommit w input v Hok (eq_sym Hop)) with "Hrelease Hi Hw") as "H".
      iApply (run_wand assign with "H"). iIntros (_) "[$ H]".
      iDestruct "H" as (t Hreplace) "Hw". iExists t. iFrame.
      iPureIntro. by apply Hstep.
  Qed.

  Definition receiver p x := (⌜p = Some src ∧ x = src⌝ ∗ root γ x)%I.
  Definition argument q input := ExceptionSlot.reference γ input q.

  Theorem set_ok :
    ExceptionSlot.identifies site m -> accurate m check -> commits ->
    release -∗ diagnostic -∗
    set_trace_spec m (ExceptionSlot.visible γ η site m Trace) receiver argument entry.
  Proof.
    intros Hid Hcheck Hcommit. iIntros "#Hrelease #Hdiag !>" (p q x e input w Hx)
      "[%Hp Hr] [-> Hi] H".
    destruct Hp as [-> ->]. specialize (Hid w e Hx). subst e.
    iDestruct "H" as (rs) "Hw".
    iPoseProof (run_assignment w rs input Hcheck Hcommit Hx with "Hrelease Hdiag Hi Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (out) "[Hi H]".
    iDestruct "H" as (t Hstep) "Hw". iExists t. iSplit; first done.
    iSplitR "Hw"; last by iExists rs.
    rewrite /receiver /argument /ExceptionSlot.reference. by iFrame.
  Qed.
End Assignment.
