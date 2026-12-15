From Stdlib Require Import List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects.
Import ListNotations.
Local Open Scope Z_scope.

(* The aggregate flag can remain set after the last individual bit has
   been consumed. It is not the disjunction of the per-signal bits. *)
Record signal_state (W : Type) := State {
  payload : W;
  tripped : bool;
  requested : Z -> bool
}.
Arguments State {W} _ _ _.
Arguments payload {W} _.
Arguments tripped {W} _.
Arguments requested {W} _.

Definition global {W} (s : signal_state W) bit := State (payload s) bit (requested s).
Definition mark {W} (s : signal_state W) n bit :=
  State (payload s) (tripped s) (fun k => if k =? n then bit else requested s k).

Lemma marked {W} (s : signal_state W) n bit : requested (mark s n bit) n = bit.
Proof. simpl. now rewrite Z.eqb_refl. Qed.

Lemma other_bit {W} (s : signal_state W) n bit k :
  k <> n -> requested (mark s n bit) k = requested s k.
Proof. intros H. simpl. apply Z.eqb_neq in H. now rewrite H. Qed.

Inductive disposition (O : Type) :=
  | Default
  | Ignore
  | Missing
  | Handler (fn : O).
Arguments Default {O}.
Arguments Ignore {O}.
Arguments Missing {O}.
Arguments Handler {O} _.

Definition enabled {O} (d : disposition O) :=
  match d with Default | Ignore => false | _ => true end.

Record signal_model (W O E : Type) := {
  maximum : nat;
  sigint : Z;
  sigint_range : 1 <= sigint <= Z.of_nat maximum;
  eligible : W -> bool;
  handler : W -> Z -> disposition O;
  (* The wakeup descriptor and evaluation breaker are binding details.
     Setting them cannot switch which thread handles Python signals. *)
  wake : Z -> W -> W -> Prop;
  gc_scheduled : W -> bool;
  collect : signal_state W -> signal_state W -> Prop;
  current_frame : W -> option O;
  unraisable : Z -> signal_state W -> signal_state W -> Prop;
  (* Includes argument materialization, callback and result release. *)
  invoke : O -> Z -> option O -> effect (signal_state W) unit E
}.
Arguments maximum {W O E} _.
Arguments sigint {W O E} _.
Arguments sigint_range {W O E} _.
Arguments eligible {W O E} _.
Arguments handler {W O E} _.
Arguments wake {W O E} _.
Arguments gc_scheduled {W O E} _.
Arguments collect {W O E} _.
Arguments current_frame {W O E} _.
Arguments unraisable {W O E} _.
Arguments invoke {W O E} _.

Section Signals.
  Context {W O E : Type}.
  Variable model : signal_model W O E.
  Local Notation state := (signal_state W).

  Definition valid n := (1 <=? n) && (n <=? Z.of_nat (maximum model)).
  Definition code n : Z := if valid n then 0 else -1.

  Definition request n (s after : state) :=
    if valid n && enabled (handler model (payload s) n) then
      exists w, wake model n (payload s) w /\
        eligible model w = eligible model (payload s) /\
        after = State w true (requested (mark s n true))
    else after = s.

  Definition interrupt := request (sigint model).

  Definition occurred (s : state) :=
    eligible model (payload s) && requested s (sigint model).

  Definition consume (s : state) :=
    if occurred s then mark s (sigint model) false else s.

  Lemma sigint_valid : valid (sigint model) = true.
  Proof.
    unfold valid. rewrite andb_true_iff, !Z.leb_le. apply sigint_range.
  Qed.

  Lemma invalid n s after :
    valid n = false -> request n s after -> code n = -1 /\ after = s.
  Proof. intros H. unfold request, code. rewrite H. auto. Qed.

  Lemma ignored n s after :
    enabled (handler model (payload s) n) = false -> request n s after -> after = s.
  Proof. intros H. unfold request. now rewrite H, andb_false_r. Qed.

  Lemma consume_once s :
    occurred (consume s) = false /\ tripped (consume s) = tripped s.
  Proof.
    unfold consume. destruct (occurred s) eqn:H; [|auto].
    split; [unfold occurred; rewrite marked, andb_false_r|]; reflexivity.
  Qed.

  Lemma interrupt_consumed s after :
    eligible model (payload s) = true ->
    enabled (handler model (payload s) (sigint model)) = true ->
    interrupt s after ->
    occurred after = true /\ requested (consume after) (sigint model) = false /\
      tripped (consume after) = true.
  Proof.
    intros Heligible Hon. unfold interrupt, request. rewrite sigint_valid, Hon.
    intros [w [Hw [He ->]]]. simpl in *. rewrite Heligible in He.
    unfold consume, occurred. simpl. rewrite He, Z.eqb_refl. simpl. now rewrite Z.eqb_refl.
  Qed.

  Definition preparatory_gc (s after : state) :=
    if gc_scheduled model (payload s) then collect model s after else after = s.

  (* Read the disposition at delivery time, after clearing the current
     bit. The callback can request the same signal again. If no callable
     remains the runtime reports an unraisable error and continues. *)
  Definition deliver frame n : effect state unit E :=
    fun s out after =>
      if requested s n then
        let ready := mark s n false in
        match handler model (payload s) n with
        | Handler fn =>
            match out with
            | Returned _ => invoke model fn n frame ready out after
            | Raised _ => exists mid, invoke model fn n frame ready out mid /\
                after = global mid true
            end
        | _ => out = Returned tt /\ unraisable model n ready after
        end
      else succeed tt s out after.

  Fixpoint scan frame (numbers : list nat) : effect state unit E :=
    match numbers with
    | [] => succeed tt
    | n :: rest => chain (deliver frame (Z.of_nat n)) (fun _ => scan frame rest)
    end.

  Definition check : effect state unit E :=
    fun s out after => exists ready, preparatory_gc s ready /\
      if eligible model (payload ready) && tripped ready then
        scan (current_frame model (payload ready)) (seq 1 (maximum model)) (global ready false) out after
      else succeed tt ready out after.

  Definition interrupt_check : effect state unit E :=
    fun s out after => exists mid, interrupt s mid /\ check mid out after.

  Lemma idle s out after :
    gc_scheduled model (payload s) = false ->
    eligible model (payload s) = false \/ tripped s = false ->
    check s out after -> out = Returned tt /\ after = s.
  Proof.
    intros Hgc Hquiet [ready [Hready H]]. unfold preparatory_gc in Hready.
    rewrite Hgc in Hready. subst ready. destruct Hquiet as [Hquiet|Hquiet];
      rewrite Hquiet in H; [assumption|now rewrite andb_false_r in H].
  Qed.

  Lemma scan_empty frame numbers s out after :
    (forall n, requested s n = false) ->
    scan frame numbers s out after -> out = Returned tt /\ after = s.
  Proof.
    intros Hnone. induction numbers as [|n rest IH]; [auto|].
    intros [[[]|e] [mid [Hfirst Hnext]]]; unfold deliver in Hfirst;
      rewrite Hnone in Hfirst; destruct Hfirst as [Hout ->]; [now apply IH|discriminate].
  Qed.

  Lemma stale s out after :
    gc_scheduled model (payload s) = false ->
    eligible model (payload s) = true ->
    (forall n, requested s n = false) ->
    check s out after -> out = Returned tt /\ after = global s false.
  Proof.
    intros Hgc Hactive Hnone [ready [Hready H]]. unfold preparatory_gc in Hready.
    rewrite Hgc in Hready. subst ready. rewrite Hactive in H. simpl in H.
    destruct (tripped s) eqn:Htrip.
    - eapply scan_empty; [|exact H]. exact Hnone.
    - destruct H as [-> ->]. destruct s; simpl in *. now subst.
  Qed.

  Lemma scan_failed frame numbers s e after :
    scan frame numbers s (Raised e) after ->
    tripped after = true /\
    exists n fn before mid, In n numbers /\
      requested before (Z.of_nat n) = true /\
      handler model (payload before) (Z.of_nat n) = Handler fn /\
      invoke model fn (Z.of_nat n) frame (mark before (Z.of_nat n) false) (Raised e) mid /\
      after = global mid true.
  Proof.
    induction numbers as [|n rest IH] in s |- *; simpl.
    - intros [H _]. discriminate.
    - rewrite chain_raised. intros [H|[[] [ready [_ H]]]].
      + unfold deliver in H. destruct (requested s (Z.of_nat n)) eqn:Hbit;
          [|destruct H as [H _]; discriminate].
        destruct (handler model (payload s) (Z.of_nat n)) as [| | |fn] eqn:Hfn;
          try (destruct H as [H _]; discriminate).
        destruct H as [mid [Hcall ->]]. split; [reflexivity|].
        exists n, fn, s, mid. auto 7.
      + destruct (IH _ H) as [Htrip [k [fn [before [mid [Hin Hrest]]]]]].
        split; [assumption|]. exists k, fn, before, mid. auto.
  Qed.

  Lemma rescheduled s e after : check s (Raised e) after -> tripped after = true.
  Proof.
    intros [ready [_ H]]. destruct (_ && _) eqn:Hactive in H; [|destruct H as [H _]; discriminate].
    apply scan_failed in H. tauto.
  Qed.
End Signals.
