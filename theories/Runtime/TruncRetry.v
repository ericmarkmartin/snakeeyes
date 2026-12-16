From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes CheckGraph GraphEdit Dispatch
  Methods Result Effects EffectTrace Conversion Integral MethodIndex IndexedInteger
  IndexedResult IntegralMethods TruncMethod NumberLong.
From SnakeEyes.Runtime Require Import TruncGraph.
From SnakeEyes.Runtime Require Import RetryOnce TruncCapture.

(* Clearing an exception can execute one more callback. Model both an
   ordinary release and a finalizer on the getter exception that changes
   the receiver's class dictionary just before the retry. *)
Inductive recovery := Keep | Rebind.
Definition cleared how err w :=
  let changed := match how with
    | Keep => replaced w
    | Rebind => Nat.eqb err getter_error || replaced w end in
  Scene (policy w) changed (installed w) (history w ++ [Release err None]).
Definition dismiss how err w after := after = cleared how err w.
Definition attempt how x := retry_once (convert x) (dismiss how).

Lemma clear_edit how err w : graph_edit (heap w) (heap (cleared how err w)).
Proof.
  destruct how; first apply SameGraph. unfold cleared.
  destruct (Nat.eqb err getter_error).
  - exact (replace_method (replaced w) (installed w)).
  - apply SameGraph.
Qed.

Definition fresh how m :=
  match first_result m with
  | Returned _ => first_scene m
  | Raised e => cleared how e (first_scene m)
  end.
Definition retry_output how m : api_result nat nat :=
  match m,how with
  | Normal,_ => Returned ninety_one
  | BadGetter,Keep => Raised getter_error
  | Promote,_ => Raised warning_error
  | _,_ => Returned seventy_two
  end.
Definition retry_scene how m :=
  let w := fresh how m in
  match m,how with
  | Normal,_ => w
  | BadGetter,Keep => emit w (Bind original)
  | Promote,_ => emit (emit (emit w (Bind original)) Warning) (Unbind (Some warning_error))
  | _,_ => next_scene w
  end.

Lemma getter_again :
  effect_at (convert receiver) (fresh Keep BadGetter)
    (Raised getter_error) (retry_scene Keep BadGetter).
Proof.
  intros out after. unfold convert. rewrite (long_other profile other _ _ (receiver_route _)).
  by apply (descriptor_failure methods profile warning failure receiver original
    (fresh Keep BadGetter) getter_error (retry_scene Keep BadGetter) (selected_receiver _)).
Qed.

Lemma warning_again how :
  effect_at (convert receiver) (fresh how Promote)
    (Raised warning_error) (retry_scene how Promote).
Proof.
  intros out after. unfold convert. rewrite (long_other profile other _ _ (receiver_route _)).
  destruct how.
  - by apply (warning_failure methods profile warning failure receiver original captured
      (fresh Keep Promote) (emit (fresh Keep Promote) (Bind original)) warning_error
      (emit (emit (fresh Keep Promote) (Bind original)) Warning)
      (retry_scene Keep Promote) (selected_receiver _)).
  - by apply (warning_failure methods profile warning failure receiver original captured
      (fresh Rebind Promote) (emit (fresh Rebind Promote) (Bind original)) warning_error
      (emit (emit (fresh Rebind Promote) (Bind original)) Warning)
      (retry_scene Rebind Promote) (selected_receiver _)).
Qed.

Lemma next_attempt how m :
  m <> Normal ->
  effect_at (convert receiver) (fresh how m) (retry_output how m) (retry_scene how m).
Proof.
  intros Hm. destruct m; first contradiction.
  - destruct how; first exact getter_again. by apply replaced_call.
  - exact (warning_again how).
  - destruct how; by apply replaced_call.
  - destruct how; by apply replaced_call.
  - destruct how; by apply replaced_call.
Qed.

Theorem retry_behavior how m :
  effect_at (attempt how receiver) (start m) (retry_output how m) (retry_scene how m).
Proof.
  have Hm : m = Normal \/ m <> Normal by destruct m; [left|right..].
  destruct Hm as [->|Hm].
  - destruct how; exact (immediate_at (convert receiver) _ (start Normal)
      ninety_one (first_scene Normal) (first_call Normal)).
  - have Hfail : exists e, first_result m = Raised e by destruct m; [contradiction|..]; eauto.
    destruct Hfail as (e & He). have Hfirst := first_call m. rewrite He in Hfirst.
    refine (retried_at _ _ _ _ _ _ _ _ Hfirst _ (next_attempt how m Hm)).
    intros after. by rewrite /fresh He.
Qed.

(* The two configurations have the very same first operation and
   first failure. Only disposing of the exception distinguishes them. *)
Theorem finalizer_changes_result :
  effect_at (convert receiver) (start BadGetter) (Raised getter_error) (first_scene BadGetter) /\
  effect_at (attempt Keep receiver) (start BadGetter) (Raised getter_error)
    (retry_scene Keep BadGetter) /\
  effect_at (attempt Rebind receiver) (start BadGetter) (Returned seventy_two)
    (retry_scene Rebind BadGetter).
Proof.
  split; first exact (first_call BadGetter).
  split; [exact (retry_behavior Keep BadGetter)|exact (retry_behavior Rebind BadGetter)].
Qed.
