From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language UpdateTrace ErrorMapping MeasuredUpdate
  FrameLink FrameExecution ReturnTrace.

(* A foreign caller may have its own exception handles. Keep the
   intermediate world that determines the interpretation of the result,
   distinct from the world after dropping the returned reference. *)
Set Default Proof Using "Type".

Section Foreign.
  Context {W Id E Slot F : Type}.
  Variable identify : W -> E -> Id.
  Variable limit : Z.
  Variable lookup : W -> Id -> option Slot.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable invoke : Slot -> Id -> effect W (length_value limit) E.
  Variable change : F -> Id -> effect W unit E.
  Variable payload : Z -> Id -> effect W Id E.
  Variable exception : W -> Id -> Prop.

  Definition foreign_model : runtime_model W Id Slot F :=
    RuntimeModel limit lookup
      (λ y w x after, ∃ e, x = identify after e ∧ missing y w e after)
      (λ s y, identify_effect identify (invoke s y))
      (λ f y, identify_effect identify (change f y))
      (λ n y, identify_effect identify (payload n y)) exception.

  Local Notation measure := (length_call limit lookup missing invoke).

  Lemma foreign_size y w out after :
    size_action foreign_model y w out after <->
    ∃ original, out = identify_result identify after original ∧ measure y w original after.
  Proof.
    split.
    - inversion 1 as [x next Hmiss Herr|s r next Hlookup Hcall]; subst.
      + destruct Herr as (e & -> & Herr). exists (Raised e). split; first done.
        by constructor.
      + destruct out as [v|x].
        * exists (Returned v). split; first done. by eapply Dispatch.
        * destruct Hcall as (e & -> & Hcall). exists (Raised e). split; first done.
          by eapply Dispatch.
    - intros (original & -> & Hcall). destruct Hcall as [e next Hmiss Herr|s r next Hlookup Hcall].
      + constructor; first done. by exists e.
      + eapply Dispatch; first done. destruct r; first done. by eexists.
  Qed.

  Variable release : Id -> option E -> W -> W -> Prop.
  Variable n : Z.
  Variable f : F.
  Variable x : Id.
  Variable w : W.
  Local Notation read := (payload n x).
  Local Notation update := (λ _ : Id, change f x).
  Local Notation observe := (measurement_run foreign_model n f x w).

  (* The final release is outside the linked machine execution. An
     earlier error skips both measurement and this release. The
     callee schedule can describe one attempt, a retry handler, or
     any other object-returning frame. *)
  Local Notation schedule := (nat -> api_result Id E -> W -> Prop).
  Definition release_after (run : schedule) count out observed after :=
    ∃ steps r mid, run steps r mid ∧
      match r with
      | Returned y => count = steps + 2 ∧ measure y mid out observed ∧
          release y (Effects.pending out) observed after
      | Raised e => count = steps + 1 ∧ out = Raised e ∧ observed = mid ∧ after = mid
      end.

  Theorem measured_schedule (first : effect W Id E) (run : schedule) out after :
    (∀ r mid, first w r mid <-> ∃ steps, run steps r mid) ->
    Effects.chain first (λ y, cleanup release y (measure y)) w out after <->
    ∃ count observed, release_after run count out observed after.
  Proof.
    intros Hschedule. split.
    - intros (r & mid & Hrun & Hnext). apply Hschedule in Hrun as (steps & Hrun).
      destruct r as [y|e].
      + destruct Hnext as (observed & Hcall & Hdrop).
        exists (steps+2), observed. by exists steps, (Returned y), mid.
      + destruct Hnext as [-> ->]. exists (steps+1), mid. by exists steps, (Raised e), mid.
    - intros (count & observed & steps & r & mid & Hrun & Hnext).
      exists r, mid. split; first by apply Hschedule; exists steps.
      destruct r; destruct Hnext as [_ Hnext]; first by exists observed.
      by destruct Hnext as [-> [_ ->]].
  Qed.

  Theorem observe_schedule p (run : schedule) count out observed after :
    (∀ steps r mid, run steps r mid ->
      object_steps foreign_model p w None steps (identify_result identify mid r) mid) ->
    release_after run count out observed after ->
    let result := length_result (identify_result identify observed out) in
    linked_run foreign_model (Callee p (ReturnLength 0)) (inl ((w,None),None))
      count result (observed,pending_error result).
  Proof.
    intros Hframe (steps & r & mid & Hrun & Hnext). apply delivery_trace.
    exists steps, (identify_result identify mid r), mid.
    split; first by apply Hframe.
    destruct r as [y|e].
    - destruct Hnext as [-> [Hcall _]]. split; first done.
      exists (identify_result identify observed out). split; last done.
      apply foreign_size. by exists out.
    - by destruct Hnext as (-> & -> & -> & _).
  Qed.

  (* The reverse direction needs a possible release on successful
     object return. It need not be an identity transition. *)
  Theorem realize_schedule p (run : schedule) count result observed :
    (∀ steps r mid, object_steps foreign_model p w None steps r mid ->
      ∃ original, r = identify_result identify mid original ∧ run steps original mid) ->
    (∀ y mid out, measure y mid out observed ->
       ∃ after, release y (Effects.pending out) observed after) ->
    linked_run foreign_model (Callee p (ReturnLength 0)) (inl ((w,None),None))
      count result (observed,pending_error result) ->
    ∃ out after, result = length_result (identify_result identify observed out) ∧
      release_after run count out observed after.
  Proof.
    intros Hframe Hrelease. rewrite delivery_trace.
    intros (steps & r & mid & Hrun & Hnext).
    apply Hframe in Hrun as (original & -> & Hrun). destruct original as [y|e].
    - destruct Hnext as (-> & value & Hcall & ->).
      apply foreign_size in Hcall as (out & -> & Hcall).
      destruct (Hrelease _ _ _ Hcall) as [after Hdrop].
      exists out, after. split; first done. by exists steps, (Returned y), mid.
    - destruct Hnext as (-> & -> & ->).
      exists (Raised e), mid. split; first done. by exists steps, (Raised e), mid.
  Qed.

  Definition release_trace := release_after (update_trace read update w).

  Theorem release_exact out after :
    Effects.chain (update_result read update) (λ y, cleanup release y (measure y)) w out after <->
    ∃ count observed, release_trace count out observed after.
  Proof. apply measured_schedule. by apply update_erase. Qed.

  Theorem observe_release count out observed after :
    release_trace count out observed after ->
    observe count (length_result (identify_result identify observed out)) observed.
  Proof.
    apply observe_schedule. intros steps r mid Hrun. apply indexed_update_trace.
    apply identify_trace. by exists r.
  Qed.

  Theorem realize_measurement count result observed :
    (∀ y mid out, measure y mid out observed ->
       ∃ after, release y (Effects.pending out) observed after) ->
    observe count result observed <->
    ∃ out after, result = length_result (identify_result identify observed out) ∧
      release_trace count out observed after.
  Proof.
    intros Hrelease. split; last first.
    { intros (out & after & -> & Htrace). by eapply observe_release. }
    apply realize_schedule; last done. intros steps r mid Hrun.
    apply (indexed_update_trace foreign_model n f x w) in Hrun. by apply identify_trace.
  Qed.
End Foreign.
