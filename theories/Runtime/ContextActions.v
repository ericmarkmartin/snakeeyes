From Stdlib Require Import ssreflect Bool List ZArith.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects LastRoot ContextEdge CacheProgram
  Exception Errors ExceptionFields.
Import ListNotations.

(* A bounded finalizer program. It observes the newly installed context,
   clears it and releases its getter reference. It enters and leaves
   with a clear indicator. Only the outer release sees the restored one. *)
Inductive event (Id : Type) :=
  | Installed (value : option Id)
  | Observed (old : Id) (value pending : option Id)
  | Released (item : Id) (visible pending : option Id).
Arguments Installed {Id} _.
Arguments Observed {Id} _ _ _.
Arguments Released {Id} _ _ _.

Record frame (Id : Type) := Frame {
  current : option Id;
  history : list (event Id)
}.
Arguments Frame {Id} _ _.
Arguments current {Id} _.
Arguments history {Id} _.

Section Steps.
  Context {Id : Type}.
  Implicit Types (w : frame Id) (x : Id) (v err : option Id).

  Definition write w v := Frame v (history w ++ [Installed v]).
  Definition observe x v err w := Frame (current w) (history w ++ [Observed x v err]).
  Definition release x err w :=
    Frame (current w) (history w ++ [Released x (current w) err]).
  Definition dispose v err w := match v with Some x => release x err w | None => w end.

  Definition cleared x w := write (observe x (current w) None w) None.
  Definition callback x w :=
    dispose (current w) None (dispose (current w) None (cleared x w)).
  Definition nested x err w := release x err (callback x w).

  Lemma disposed v err w : current (dispose v err w) = current w.
  Proof. by destruct v. Qed.

  Lemma nested_empty x err w : current (nested x err w) = None.
  Proof. by rewrite /nested /callback /= !disposed. Qed.
End Steps.

Section Program.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Variable hook : Id.
  Local Notation src := (owner site).
  Implicit Types (rs : gmultiset Id) (x : Id) (w : frame Id) (err : option Id).

  (* Only this finalizer runs. Other deaths are quiet. Include every
     ordinary occurrence, the pending indicator and all incoming edges
     in the check, excluding exactly the occurrence being released. *)
  Definition fires x w rs err :=
    bool_decide (x = hook ∧ x ≠ src) &&
    last_root (heap site (current w)) (register rs err) x.

  Definition finish x w rs err :=
    if fires x w rs err then nested x err w else release x err w.

  Definition after w v rs err :=
    let mid := write w v in
    match current w with
    | Some x => finish x mid rs err
    | None => mid
    end.

  Lemma retained x w rs err :
    x ∈ register rs err -> fires x w rs err = false.
  Proof.
    intros Hx. apply not_true_is_false. rewrite /fires andb_true_iff last_root_exact.
    by intros [_ [Hfree _]].
  Qed.

  Lemma linked_again x w rs err :
    current w = Some x -> fires x w rs err = false.
  Proof.
    intros Hx. rewrite /fires Hx.
    rewrite (edge_keeps_live _ _ _ _ _ (present site _) (target_edge site x)).
    by apply andb_false_r.
  Qed.

  Lemma assign_back w rs err : after w (current w) rs err =
      dispose (current w) err (write w (current w)).
  Proof.
    rewrite /after. destruct (current w) as [x|]; last done.
    by rewrite /finish (linked_again x (write w (Some x)) rs err eq_refl).
  Qed.

  Lemma pending_old w x v rs : current w = Some x ->
    after w v rs (Some x) = release x (Some x) (write w v).
  Proof.
    intros Hx. rewrite /after Hx /finish retained; first done. simpl. multiset_solver.
  Qed.

  Lemma nested_result w x v rs err :
    current w = Some x -> fires x (write w v) rs err = true ->
    current (after w v rs err) = None.
  Proof. intros Hx Hfire. by rewrite /after Hx /finish Hfire nested_empty. Qed.

  (* The public field model hides the ordinary ledger and admits either
     trace for the designated hook. Its concrete program selects just one. *)
  Definition released err x w t :=
    t = release x err w ∨ (x = hook ∧ x ≠ src ∧ current w ≠ Some x ∧
      err ≠ Some x ∧ t = nested x err w).

  Lemma finish_ok x w rs err : released err x w (finish x w rs err).
  Proof.
    rewrite /finish. destruct (fires x w rs err) eqn:Hfires; last by left.
    right. have Hfield : current w ≠ Some x.
    { intros Hcurrent. by rewrite (linked_again x _ _ _ Hcurrent) in Hfires. }
    have Hpending : err ≠ Some x.
    { intros ->. rewrite retained in Hfires; first done. simpl. multiset_solver. }
    rewrite /fires andb_true_iff bool_decide_eq_true in Hfires. naive_solver.
  Qed.
End Program.

(* The public model identifies one receiver. Its other fields remain
   fixed throughout this program. A surrounding model using them as
   graph edges supplies them in the site's baseline record. *)
Record metadata (Id : Type) := Metadata {
  arguments : Id;
  cause : option Id;
  trace : option Id;
  hidden : bool;
  class_name : list Z;
  handled_error : option Id;
  python_none : Id
}.
Arguments Metadata {Id} _ _ _ _ _ _ _.
Arguments arguments {Id} _.
Arguments cause {Id} _.
Arguments trace {Id} _.
Arguments hidden {Id} _.
Arguments class_name {Id} _.
Arguments handled_error {Id} _.
Arguments python_none {Id} _.

Section Model.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Variable hook : Id.
  Variable data : metadata Id.
  Local Notation src := (owner site).
  Local Notation cls := (class_id (baseline site)).

  Definition receiver : exception_view (frame Id) Id Id.
  Proof.
    refine {| instance := id;
      instance_of := λ _ x, if bool_decide (x = src) then Some src else None;
      class_of := λ _ _,cls;
      class_valid := λ _ x,x = cls;
      subclass := λ _ x y,bool_decide (x = y);
      group_items := λ _ _,None;
      traceback := λ _ _,trace data;
      handled := λ _,handled_error data;
      none_object := python_none data |}.
    - intros w x e. destruct (bool_decide (x = src)) eqn:Hx; last done. apply bool_decide_eq_true in Hx. intros [= <-]. by subst x.
    - intros w x _. by apply bool_decide_eq_true.
  Defined.

  Definition model : field_model (frame Id) Id Id :=
    {| view := receiver;
       args := λ _ _,arguments data;
       linked := λ k w _,match k with Cause => cause data | ContextLink => current w end;
       suppressed := λ _ _,hidden data;
       type_name := λ _ _,class_name data;
       is_trace := λ _ x,trace data = Some x;
       install := λ f e v w t,f = Link ContextLink ∧ e = src ∧ t = write w v;
       release_field := released site hook;
       bad_trace := λ _ _ _ _,False |}.

  Lemma identifies w : instance_of (view model) w src = Some src.
  Proof. simpl. by rewrite bool_decide_true. Qed.

  Lemma commits w v : commit model (Link ContextLink) src v w (write w v).
  Proof.
    split; first by repeat split. split; first done. split; last done.
    by intros [| |[|]].
  Qed.

  Lemma replaces w v rs err :
    replace model (Link ContextLink) src v w err (after site hook w v rs err).
  Proof.
    exists (write w v). split; first apply commits.
    change (clear_effect (released site hook err) (current w)
      (write w v) (after site hook w v rs err)).
    rewrite /after. destruct (current w); last done. apply finish_ok.
  Qed.
End Model.
