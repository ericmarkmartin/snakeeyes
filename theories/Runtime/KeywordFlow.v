From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords KeywordCode.

(* The receiver tuple and keyword dictionary are fixed for one call.
   Their contents and any error constructor are world-dependent.
   A publication can record the write in the world for callbacks. *)
Record operations (W O E : Type) := Operations {
  lookup_key : text -> effect W (option O) E;
  published : O -> W -> W;
  release : O -> W -> W -> Prop;
  diagnose : diagnostic -> W -> E -> W -> Prop
}.
Arguments Operations {W O E} _ _ _ _.
Arguments lookup_key {W O E} _.
Arguments published {W O E} _.
Arguments release {W O E} _.
Arguments diagnose {W O E} _.

(* A cell receives the address valid at publication. In particular a
   later callback may have left no live borrow of the stored identity. *)
Definition record (W O E : Type) := report (W * O) E.

Definition prepend {A E : Type} (x : option A) (tail : report A E) :=
  Report (x :: writes tail) (status tail).

Section Flow.
  Context {W O E : Type}.
  Variable m : operations W O E.
  Local Notation action := (W -> record W O E -> W -> Prop).

  Definition ready keep x w := if keep then published m x w else w.
  Definition updated (keep : bool) x w (tail : record W O E) :=
    if keep then prepend (Some (w,x)) tail else tail.

  (* A lookup hit and a positional load both yield an owned temporary.
     The write, if any, occurs before releasing it. *)
  Definition temporary keep x (next : action) w out after :=
    exists fresh tail, release m x (ready keep x w) fresh /\
      next fresh tail after /\ out = updated keep x w tail.

  Definition branch keep (miss hit : action) answer mid out after :=
    match answer with
    | Raised e => out = rejected e /\ after = mid
    | Returned None => miss mid out after
    | Returned (Some x) => temporary keep x hit mid out after
    end.

  Fixpoint run (task : code O) : action :=
    match task with
    | Done => λ w out after, out = accepted [] /\ after = w
    | Error problem => λ w out after, exists e, out = rejected e /\ diagnose m problem w e after
    | Positional x next => temporary true x (run next)
    | Skip next => λ w out after, exists tail, run next w tail after /\ out = prepend None tail
    | Lookup key keep miss hit => λ w out after, exists answer mid,
        lookup_key m key w answer mid /\ branch keep (run miss) (run hit) answer mid out after
    end.

  Lemma temporary_bound keep x (next : action) n w out after :
    (forall w r last, next w r last -> length (writes r) <= n) ->
    temporary keep x next w out after ->
    length (writes out) <= (if keep then S n else n).
  Proof.
    intros Hbound (fresh & tail & _ & H & ->). specialize (Hbound _ _ _ H).
    destruct keep; simpl; lia.
  Qed.

  Theorem run_bound task w out after :
    run task w out after -> length (writes out) <= space task.
  Proof.
    revert w out after.
    induction task as [|why|x rest IH|rest IH|key keep miss Hmiss hit Hhit];
      intros w out after; cbn [run space].
    - by intros [-> _].
    - by intros (e & -> & _).
    - apply (temporary_bound true x _ _ _ _ _ IH).
    - intros (tail & H & ->). simpl. by apply le_n_S, (IH w tail after).
    - intros ([[x|]|e] & mid & Hget & H).
      + eapply Nat.le_trans; [apply (temporary_bound keep x _ _ _ _ _ Hhit H)|lia].
      + specialize (Hmiss _ _ _ H). lia.
      + destruct H as [-> _]. simpl. lia.
  Qed.

  Corollary caller_bound p names args remaining w out after :
    run (compile p names args remaining) w out after ->
    length (writes out) <= length names.
  Proof. intros H. exact (Nat.le_trans _ _ _ (run_bound _ _ _ _ H) (enough _ _ _ _)). Qed.
End Flow.

Section Output.
  Context {W O E : Type}.
  Definition erase (r : record W O E) : report O E :=
    Report (option_map snd <$> writes r) (status r).

  Definition accessible {A} (live : W -> O -> Prop) (address : W -> O -> A)
      (after : W) (r : record W O E) :=
    Forall (λ saved, live after saved.2 /\ address saved.1 saved.2 = address after saved.2)
      (omap id (writes r)).

  Lemma usable_word {A} live (address : W -> O -> A) after r i w x :
    accessible live address after r -> writes r !! i = Some (Some (w,x)) ->
    live after x /\ address w x = address after x.
  Proof.
    intros Hlive Hx. unfold accessible in Hlive.
    apply (proj1 (Forall_forall _ _) Hlive (w,x)).
    clear Hlive. revert i Hx.
    induction (writes r) as [|[a|] rest IH]; intros [|i] Hx; try done.
    - simplify_eq/=. by left.
    - right. by apply (IH i).
    - by apply (IH i).
  Qed.
End Output.
