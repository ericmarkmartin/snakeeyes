From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import LengthHint Collections SequenceIterator ArrayTrace ArrayWorker ArrayResize.
From SnakeEyes.Runtime Require Import HintProgram HintExample ArrayShape.
From SnakeEyes.Runtime Require Import EffectTrace HintTrace ArrayDrainExample.
From SnakeEyes.Runtime Require Import ArrayClient.
From SnakeEyes.Runtime Require Import ArrayEnd EffectInvariant ArrayInvariant.

(* The source is an iterable with its own identity. No constructor
   replaces it with an exact list or tuple, including during cleanup. *)
Definition separate (x : obj) := x <> Source.
Definition safe (w : world) :=
  match output w with Some (x,_) => separate x | None => True end.
Definition private_array (c : cursor obj) := separate (target c).

Lemma safe_start xs : safe (start xs).
Proof. done. Qed.

Lemma routed_source base kind w :
  safe w -> routed (observer base) custom kind w Source.
Proof.
  intros Hsafe. destruct kind; first done.
  unfold safe in Hsafe. rewrite /routed /observer /= /observe.
  destruct (output w) as [[x xs]|]; last done.
  destruct (events w) as [|[] tail]; try done.
  destruct (latest _ ) as [[]|]; try done;
    destruct (decide (x = Source)); [contradiction|done|contradiction|done].
Qed.

Lemma close_safe x err w : safe w -> safe (close x err w).
Proof. by destruct x,err. Qed.

Lemma cancel_safe kind c e w :
  private_array c -> safe w -> safe (cancel kind c e w).
Proof. by destruct kind. Qed.

Section Storage.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable f : failure.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Variable valid : A -> Prop.
  Hypothesis Hdst : separate dst.
  Hypothesis Hdeliver : forall c, private_array c -> separate (deliver_to c).
  Hypothesis Hreply : forall c, private_array c -> valid (reply c).
  Local Notation service := (allocator kind f dst deliver_to reply).
  Local Notation p := (worker (maximum:=maximum) kind service (read f)).
  Local Notation m := (ArrayProgram.model p).

  Lemma prepare_safe stage c item :
    private_array c ->
    respects safe private_array (related (prepare kind service stage c item)).
  Proof.
    intros Hc w r last Hsafe Hrun. apply pair_of in Hrun.
    rewrite /prepare in Hrun.
    destruct (request kind stage c) as [amount|]; last by injection Hrun as <- <-.
    change (ArrayResize.resize service stage c amount w)
      with (resize kind f stage c amount w) in Hrun.
    destruct (resize kind f stage c amount w) as [[x|e|e] mid] eqn:Hresize;
      injection Hrun as <- <-.
    - split.
      + have Hobs : output mid = output w.
        { rewrite /resize in Hresize.
          destruct f as [| |s|s]; try destruct (same_stage stage s);
            inversion Hresize; done. }
        by rewrite /safe Hobs.
      + rewrite /resize in Hresize.
        destruct f as [| |s|s]; try destruct (same_stage stage s);
          try discriminate; injection Hresize as <- <-; destruct kind,stage;
          unfold valid_result, private_array, separate in *; simpl; try discriminate; done.
    - split; last done. apply cancel_safe; first done.
      rewrite /resize in Hresize.
      destruct f as [| |s|s]; try destruct (same_stage stage s);
        try discriminate; injection Hresize as _ <-; by destruct item.
    - split; last done. rewrite /resize in Hresize.
      destruct f as [| |s|s]; try destruct (same_stage stage s);
        try discriminate; injection Hresize as _ <-; by destruct item.
  Qed.

  Lemma append_safe c x :
    private_array c -> respects safe private_array (store m c x).
  Proof.
    intros Hc w r after Hsafe Hstore. apply (stored_result p) in Hstore.
    change (append kind service c x w = (r,after)) in Hstore.
    have Hprepare := prepare_safe Grow c (Some x) Hc w _ _ Hsafe ltac:(split; reflexivity).
    rewrite /append /bind in Hstore.
    destruct (prepare kind service Grow c (Some x) w) as [[d|e] mid];
      injection Hstore as <- <-; exact Hprepare.
  Qed.

  Lemma finish_safe c :
    private_array c -> respects safe valid (ArrayDrain.finish m c).
  Proof.
    intros Hc w r after Hsafe Hfinish. apply (finished_result p) in Hfinish.
    change (ArrayResize.finish kind service c w = (r,after)) in Hfinish.
    have Hprepare := prepare_safe Trim c None Hc w _ _ Hsafe ltac:(split; reflexivity).
    rewrite /ArrayResize.finish /bind in Hfinish.
    destruct (prepare kind service Trim c None w) as [[d|e] mid]; injection Hfinish as <- <-.
    - split; [exact (Hdeliver d (proj2 Hprepare))|exact (Hreply d (proj2 Hprepare))].
    - exact Hprepare.
  Qed.

  Lemma builder_safe it token n :
    respects safe valid (build m it token n).
  Proof.
    apply (build_safe _ _ _ _ private_array). constructor.
    - intros size w r after Hsafe [-> ->]. by split.
    - intros w r after Hsafe Hread. apply (read_result p) in Hread.
      change (read f it token w = (r,after)) in Hread. rewrite /read in Hread.
      destruct (input w); first destruct f; injection Hread as <- <-; done.
    - apply append_safe.
    - apply finish_safe.
    - intros c e w after Hc Hsafe ->. by apply cancel_safe.
  Qed.
End Storage.

Lemma preserves f n kind x :
  respects safe separate (collect_iterator (ArrayClient.protocol f n) kind x).
Proof.
  apply convert_safe. constructor.
  - intros src. apply constant. done.
  - intros k src. exact (stationary safe (λ _, True) _ (λ _, n)
      (estimate_at n k src) ltac:(done)).
  - intros y err w after Hsafe ->. by apply close_safe.
  - apply constant. discriminate.
  - intros dst it token amount Hdst.
    apply (builder_safe ListPayload f dst (λ _, dst) (λ _, tt)); done.
  - intros it amount. apply (builder_safe TuplePayload f Target target target);
      [discriminate|done|done].
Qed.

Lemma contract_safe base f n kind w out after :
  safe w ->
  collect_call (profile base f n) (sequence_op kind) Source w out after ->
  safe after /\ valid_result separate out.
Proof.
  intros Hsafe Hrun. have Hroute := routed_source base kind w Hsafe.
  apply (SequenceIterator.selected _ _ _ _ _ _ _ _ Hroute) in Hrun as [Hstep _].
  exact (preserves _ _ _ _ _ _ _ Hsafe Hstep).
Qed.
