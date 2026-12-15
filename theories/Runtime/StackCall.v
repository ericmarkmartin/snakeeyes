From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed Calls Lookup Names VectorCall
  BuildValue BuildGroup BuildDrain BuildStack BuildPlan VariadicCalls.

(* The heap buffer is reserved before any format unit runs. Both the
   argument stack and this buffer are separate from a Python tuple. *)
Record stack_memory (W E : Type) := Memory {
  reserve : nat -> effect W unit E;
  free : nat -> option E -> W -> W -> Prop
}.
Arguments Memory {W E} _ _.
Arguments reserve {W E} _.
Arguments free {W E} _.

Section Calls.
  Context {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable mem : stack_memory W E.
  Local Notation core := (builder m).
  Local Notation task := (effect W Id E).
  Local Notation route := (dispatch (calls (vectors m))).
  Local Notation drop := (BuildValue.release core).
  Implicit Types (jobs : list task) (x f : Id).

  Definition process f := stack core replace (apply_stack m f).

  Definition run f jobs (used : bool) : task := λ w out after,
    if bool_decide (length jobs ≤ 5)%nat
    then used = true /\ process f jobs w out after
    else exists allocated mid, reserve mem (length jobs) w allocated mid /\
      match allocated with
      | Returned _ => used = true /\
          cleanup (free mem) (length jobs) (process f jobs) mid out after
      | Raised e => used = false /\ out = Raised e /\ after = mid
      end.

  Definition call x (key : option text) jobs :=
    match key with
    | None => run x jobs
    | Some key => named_with m x key (λ f, run f jobs)
    end.

  Lemma local_stack f jobs used w out after :
    fits_stack false (length jobs) ->
    run f jobs used w out after <-> used = true /\ process f jobs w out after.
  Proof. intros Hfit. by rewrite /run bool_decide_true. Qed.

  Lemma reserve_failure f jobs w out after :
    run f jobs false w out after <->
    ~fits_stack false (length jobs) /\
      exists e, out = Raised e /\ reserve mem (length jobs) w (Raised e) after.
  Proof.
    rewrite /run. case_bool_decide as Hfit; first by split; [intros [[=]]|intros [Hn _]].
    split.
    - intros ([[]|e] & mid & Hr & Hstep); first by destruct Hstep as [[=] _].
      destruct Hstep as [_ [-> ->]]. split; first done. by exists e.
    - intros [_ (e & -> & Hr)]. by exists (Raised e),after.
  Qed.

  Lemma run_success f jobs used w x after :
    run f jobs used w (Returned x) after -> used = true.
  Proof.
    destruct used; first done. intros Hrun. apply reserve_failure in Hrun as (_ & e & Hbad & _).
    discriminate.
  Qed.

  Lemma success x key jobs used w y after :
    call x key jobs used w (Returned y) after -> used = true.
  Proof.
    destruct key as [key|]; last by apply run_success.
    intros ([f|e] & mid & _ & Hrun); last by destruct Hrun as (_ & Hbad & _).
    destruct Hrun as (last & Hrun & _). destruct (route mid f);
      try by eapply run_success; eauto.
    by destruct Hrun as (_ & e & Hbad & _).
  Qed.

  Lemma missing x key jobs used w out after :
    (forall f mid, ~read_name (names m) Attribute x key w (Returned f) mid) ->
    call x (Some key) jobs used w out after ->
    used = false /\ read_name (names m) Attribute x key w out after.
  Proof.
    intros Hmiss ([f|e] & mid & Hr & Hrun).
    - exfalso. by apply (Hmiss f mid).
    - by destruct Hrun as [-> [-> ->]].
  Qed.

  Lemma resolved x key jobs used w out after f mid :
    (forall r last, read_name (names m) Attribute x key w r last ->
        r = Returned f /\ last = mid) ->
    route mid f ≠ NotCallable ->
    call x (Some key) jobs used w out after ->
    cleanup drop f (run f jobs used) mid out after.
  Proof.
    intros Hlookup Hcall (r & last & Hread & Hrun).
    destruct (Hlookup _ _ Hread) as [-> ->].
    destruct Hrun as (next & Hrun & Hd). exists next. split; last done.
    by destruct (route mid f).
  Qed.

  Lemma noncallable x key jobs used w out after f mid :
    (forall r last, read_name (names m) Attribute x key w r last ->
        r = Returned f /\ last = mid) ->
    route mid f = NotCallable ->
    call x (Some key) jobs used w out after ->
    used = false /\ cleanup drop f (reject (not_callable m f)) mid out after.
  Proof.
    intros Hlookup Hcall (r & last & Hread & Hrun).
    destruct (Hlookup _ _ Hread) as [-> ->].
    destruct Hrun as (next & Hrun & Hd). rewrite Hcall in Hrun. destruct Hrun as [-> Hrun].
    split; first done. by exists next.
  Qed.

  (* The previously checked flat object profile remains exact. *)
  Theorem flat x key (args : list (ownership * Id)) used w out after :
    fits_stack false (length args) ->
    call x key (transfers args.*2) used w out after <->
    by_format m x key Automatic args used w out after.
  Proof.
    intros Hfit.
    have Hrun : forall f w out after,
      run f (transfers args.*2) used w out after <->
      used = true /\ formatted m f Automatic args w out after.
    { intros f start r s.
      have Hsize : fits_stack false (length (transfers (E:=E) (W:=W) args.*2))
        by rewrite /transfers !length_fmap.
      rewrite (local_stack _ _ _ _ _ _ Hsize).
      by rewrite /process /stack values. }
    destruct key as [key|]; last by apply Hrun.
    split; intros (r & mid & Hlookup & Hstep); exists r,mid; split; try done;
      destruct r as [f|e]; try done;
      destruct Hstep as (last & Hstep & Hdrop); exists last; split; try done;
      destruct (route mid f); try done; by apply Hrun.
  Qed.
End Calls.
