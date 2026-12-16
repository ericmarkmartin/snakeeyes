From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list gmultiset gmap.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Text ParseArgs ParseKeywords
  KeywordCode KeywordFlow KeywordRun KeywordEdit KeywordHeap.

(* The same comparisons with an independent caller root for the first
   named argument. Deleting its dictionary entry no longer retires it. *)
Definition protected := reserved ⊎ {[+ early +]}.
Definition graph w := image (behavior w) (compared w).
Definition update key w :=
  if bool_decide (key = trigger (behavior w))
  then Scene (behavior w) true (Compare key :: history w)
  else w.
Definition check key w := ((compare_key key w).1,update key w).
Definition pinned : machine scene nat nat :=
  Machine check (publish model) (drop model) (abort model).

Lemma update_heap key w :
  heap (update key w) = heap (compare_key key w).2.
Proof.
  destruct w as [mode changed history]. rewrite /update /compare_key.
  destruct (bool_decide _); last done. by destruct mode,changed.
Qed.

Lemma update_change key w : change w (update key w).
Proof. unfold update. by destruct (bool_decide _). Qed.

Lemma update_available key w : available (update key w) (compare_key key w).1.
Proof.
  have H := compare_live key w. rewrite /available.
  destruct (compare_key key w).1 as [[x|]|e] eqn:Hanswer; try done;
    rewrite update_heap; rewrite /available Hanswer in H; done.
Qed.

Lemma included w x : live (heap w) x -> live (graph w) x.
Proof.
  rewrite /heap /graph. destruct (gone _ _); last done.
  intros [d H]. exists d. rewrite /object_at lookup_insert_Some in H.
  by destruct H as [[_ Hbad]|[_ H]].
Qed.

Lemma retained w : live (graph w) early.
Proof. exists plain. apply attached. Qed.

Lemma ready w : rooted (graph w) protected.
Proof.
  intros x. rewrite /protected gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
  intros [Hx | ->]; last apply retained. by apply included, rooted_at.
Qed.

Definition pattern := Pattern 2 1 0.
Definition mode (fails : bool) := if fails then Throw else Remove.
Definition before fails := initial (mode fails).
Definition after fails :=
  Scene (mode fails) true (if fails then later_events else Drop late :: Store late :: later_events).
Definition task := compile pattern sparse_names [first] 2.

Lemma pattern_names : signature pattern sparse_names.
Proof.
  destruct valid_triple as [_ [j [named [Hnames [Hj Hrest]]]]].
  split; first done. by exists j,named.
Qed.

Lemma parsed fails out last :
  run (as_operations pinned) task (before fails) out last ->
  erase out = response (mode fails) /\ last = after fails.
Proof. rewrite run_iff. intros [-> ->]. by destruct fails. Qed.

Lemma written fails out last :
  run (as_operations pinned) task (before fails) out last ->
  exists saved, writes out !! 1 = Some (Some (saved,early)).
Proof. rewrite run_iff. intros [-> _]. destruct fails; eexists; reflexivity. Qed.

Definition result (fails : bool) := if fails then Raised lookup_error else Returned early.
Definition roots (fails : bool) :=
  protected ⊎ {[+ if fails then lookup_error else early +]}.

Lemma last_release fails :
  heap_closed (<[early := None]> (graph (after fails))).
Proof. destruct fails; [exact (closed (finished Throw))|exact (closed (finished Remove))]. Qed.
