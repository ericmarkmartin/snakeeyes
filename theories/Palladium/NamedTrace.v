From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Named Correspondence NamedRuns ReturnObject
  NamedUpdate UpdateTrace.

Local Open Scope string_scope.
Section Named.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation active := (return_model m).
  Local Notation machine := (named_machine (Name := string) active).
  Local Notation term := (named_process string Id (result_call F)).
  Local Notation state := (machine_state (result_world W Id) Id).

  Definition runs_to (p : term) (σ : state) k v τ :=
    language.nsteps (Λ := machine) k ([p],σ) [] ([NamedFinished v],τ).

  Local Lemma finish_inv u σ k v τ :
    runs_to (NamedFinished u) σ k v τ -> k = 0 ∧ v = u ∧ τ = σ.
  Proof.
    intros Hrun. inversion Hrun as [|count initial middle stop obs tail Hstep Hrest]; subst.
    - done.
    - destruct (named_singleton _ _ _ _ _ Hstep) as (q & state' & _ & _ & Hbad). inversion Hbad.
  Qed.

  Local Lemma frame_inv xs zs body σ k v τ :
    runs_to (NamedFrame xs zs body) σ k v τ ->
    ∃ count q σ', k = S count ∧ named_step active (NamedFrame xs zs body) σ q σ' ∧
      runs_to q σ' count v τ.
  Proof.
    intros Hrun. inversion Hrun as [|count initial middle stop obs tail Hstep Hrest]; subst.
    destruct (named_singleton _ _ _ _ _ Hstep) as (q & state' & -> & -> & Hnext).
    destruct tail; last done. by exists count, q, state'.
  Qed.

  Local Notation env x y := [("picked",y);("xs",x)].
  Local Lemma publication_inv x y w k v τ :
    runs_to (NamedFrame (env x y) [] (NReturnObject "picked")) ((w,None),None) k v τ ->
    k = 2 ∧ v = Returned 0%Z ∧ τ = ((w,Some y),None).
  Proof.
    intros (count & q & σ & -> & Hstep & Hrest)%frame_inv.
    inversion Hstep; subst.
    lazymatch goal with
    | Hget : fetch _ _ = Some ?id, Hact : invoke_callback _ _ ?id _ _ _ |- _ =>
        change (Some y = Some id) in Hget; injection Hget as <-;
        destruct Hact as (_ & -> & ->)
    end.
    apply frame_inv in Hrest as (k' & q & σ & -> & Hconstant & Hfinal).
    inversion Hconstant; subst. apply finish_inv in Hfinal. naive_solver.
  Qed.

  Variable n : Z.
  Variable f : F.
  Variable x : Id.
  Variable w : W.
  Local Notation read := (read_payload m n x).
  Local Notation change_list := (λ _ : Id, invoke_callback m f x).
  Local Notation trace := (update_trace read change_list w).
  Local Notation entry := (NamedFrame [("xs",x)] [] (named_update "xs" "picked" n f)).

  Definition update_run count status final := runs_to entry ((w,None),None) count status final.

  Theorem execution_trace count status final :
    update_run count status final ->
    ∃ out after, trace count out after ∧ status = result_status out ∧
      final = ((after,result_channel out),pending_error out).
  Proof.
    intros (k & q & σ & -> & Hstep & Hrest)%frame_inv.
    inversion Hstep; subst.
    lazymatch goal with
    | Hget : fetch _ _ = Some ?id, Hact : read_payload _ _ ?id _ ?r ?state' |- _ =>
      change (Some x = Some id) in Hget; injection Hget as <-;
      destruct state' as [mid channel]; destruct Hact as (_ & Hread & Hch);
      simpl in Hch; subst channel; destruct r as [y|e]
    end.
    - apply frame_inv in Hrest as (k' & q & σ & -> & Hcall & Hnext).
      inversion Hcall; subst.
      lazymatch goal with
      | Hget : fetch _ _ = Some ?id, Hact : invoke_callback _ _ ?id _ ?r ?state' |- _ =>
        change (Some x = Some id) in Hget; injection Hget as <-;
        destruct state' as [after channel]; destruct Hact as (_ & Hwrite & Hch);
        simpl in Hch; subst channel; destruct r as [[]|e]
      end.
      + apply publication_inv in Hnext as (-> & -> & ->).
        exists (Returned y), after. split; last done. by econstructor.
      + apply finish_inv in Hnext as (-> & -> & ->).
        exists (Raised e), after. split; last done. by econstructor.
    - apply finish_inv in Hrest as (-> & -> & ->).
      exists (Raised e), mid. split; last done. by constructor.
  Qed.

  Theorem trace_execution count out after :
    trace count out after ->
    update_run count (result_status out) ((after,result_channel out),pending_error out).
  Proof.
    intros Hrun. inversion Hrun as [e last Hread | y mid e last Hread Hwrite |
      y mid last Hread Hwrite]; subst.
    - eapply named_prepend; last exact (language.nsteps_refl _).
      eapply NBindItemStep with (v := x) (r := Raised e) (after := (after,None)); done.
    - eapply named_prepend.
      + eapply NBindItemStep with (v := x) (r := Returned y) (after := (mid,None)); done.
      + eapply named_prepend; last exact (language.nsteps_refl _).
        eapply NCallStep with (v := x) (r := Raised e) (after := (after,None)); done.
    - eapply named_prepend.
      + eapply NBindItemStep with (v := x) (r := Returned y) (after := (mid,None)); done.
      + eapply named_prepend.
        * eapply NCallStep with (v := x) (r := Returned tt) (after := (after,None)); done.
        * eapply named_prepend.
          -- eapply NCallStep with (v := y) (r := Returned tt) (after := (after,Some y)); done.
          -- eapply named_prepend; last exact (language.nsteps_refl _). apply NConstantStep.
  Qed.

  Theorem update_run_exact count out after :
    update_run count (result_status out) ((after,result_channel out),pending_error out) <->
    trace count out after.
  Proof.
    split; last apply trace_execution.
    intros (r & state' & Htrace & Hstatus & Heq)%execution_trace.
    destruct r, out; simpl in *; by simplify_eq.
  Qed.

  Corollary update_result_exact out after :
    update_result read change_list w out after <->
    ∃ count, update_run count (result_status out) ((after,result_channel out),pending_error out).
  Proof. rewrite update_erase. by setoid_rewrite update_run_exact. Qed.
End Named.
