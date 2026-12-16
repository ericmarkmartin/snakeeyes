From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits KeywordCode.

(* A mixed-unit scan interleaves conversion with fresh observations of
   the keyword dictionary. A hit, including a duplicate check, owns a
   temporary. Its release can run Python even with an exception pending. *)
Record control (W O E : Type) := Control {
  get : text -> effect W (option O) E;
  release : O -> option E -> W -> W -> Prop;
  diagnose : diagnostic -> W -> E -> W -> Prop
}.
Arguments Control {W O E} _ _ _.
Arguments get {W O E} _.
Arguments release {W O E} _.
Arguments diagnose {W O E} _.

Section Scan.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable c : control W O E.
  Local Notation action :=
    (list A -> W -> list (progress Y) -> api_result unit E -> W -> Prop).

  Definition unvisited (us : list A) := repeat (@Skipped Y) (length us).

  Definition resume (next : action) (reply : unit_result Y E) us w steps out after :=
    match reply with
    | Returned (y,b) =>
        exists tail, steps = Wrote y b :: tail /\ next us w tail out after
    | Raised (written,e) =>
        steps = FailedAt written :: unvisited us /\ out = Raised e /\ after = w
    end.

  Definition temporary (keep : bool) x (next : action) : action :=
    if keep then
      λ us w steps out after,
        match us with
        | [] => False
        | a :: rest => exists reply mid fresh,
            advance m a x w reply mid /\ release c x (unit_error reply) mid fresh /\
            resume next reply rest fresh steps out after
        end
    else
      λ us w steps out after, exists fresh,
        release c x None w fresh /\ next us fresh steps out after.

  Definition branch keep (miss hit : action) reply us mid steps out after :=
    match reply with
    | Raised e => steps = unvisited us /\ out = Raised e /\ after = mid
    | Returned None => miss us mid steps out after
    | Returned (Some x) => temporary keep x hit us mid steps out after
    end.

  Fixpoint scan (task : code O) : action :=
    match task with
    | Done => λ us w steps out after,
        steps = unvisited us /\ out = Returned tt /\ after = w
    | Error why => λ us w steps out after, exists e,
        steps = unvisited us /\ out = Raised e /\ diagnose c why w e after
    | Positional x next => temporary true x (scan next)
    | Skip next => λ us w steps out after,
        match us with
        | [] => False
        | _ :: rest => exists tail,
            steps = Skipped :: tail /\ scan next rest w tail out after
        end
    | Lookup key keep miss hit => λ us w steps out after, exists reply mid,
        get c key w reply mid /\ branch keep (scan miss) (scan hit) reply us mid steps out after
    end.

  Definition parse task us w r after :=
    exists steps out mid, scan task us w steps out mid /\
      complete m us steps out mid after /\ r = finished steps out.

  Definition sized (k : action) := forall us w steps out after,
    k us w steps out after -> length steps = length us.

  Lemma temporary_length keep x next : sized next -> sized (temporary keep x next).
  Proof.
    intros H us w steps out after. destruct keep.
    - destruct us as [|a us]; first done.
      intros ([[y b]|[v e]] & mid & fresh & _ & _ & Hrun).
      + destruct Hrun as (tail & -> & Htail). by rewrite /= (H _ _ _ _ _ Htail).
      + destruct Hrun as [-> _]. by rewrite /unvisited /= repeat_length.
    - intros (fresh & _ & Htail). exact (H _ _ _ _ _ Htail).
  Qed.

  Theorem scan_length task : sized (scan task).
  Proof.
    induction task as [|why|x next IH|next IH|key keep miss IH hit IH']; cbn [scan].
    - intros us w steps out after [-> _]. by rewrite /unvisited repeat_length.
    - intros us w steps out after (e & -> & _). by rewrite /unvisited repeat_length.
    - by apply temporary_length.
    - intros [|a us] w steps out after; first done.
      intros (tail & -> & Hrun). by rewrite /= (IH _ _ _ _ _ Hrun).
    - intros us w steps out after ([[x|]|e] & mid & _ & H).
      + exact (temporary_length _ _ _ IH' _ _ _ _ _ H).
      + exact (IH _ _ _ _ _ H).
      + destruct H as [-> _]. by rewrite /unvisited repeat_length.
  Qed.

  Theorem output_count task us w r after :
    parse task us w r after -> length (outputs r) = length us.
  Proof.
    intros (steps & out & mid & H & _ & ->). rewrite /= length_fmap.
    exact (scan_length _ _ _ _ _ _ H).
  Qed.

  (* Check preconditions exactly where each converter runs. If a unit
     succeeded, the next check is in the state after its argument was
     released. Failure, skip and duplicate tests have no converter. *)
  Variable permit : A -> O -> W -> Prop.
  Definition safe_temporary (keep : bool) x (next : list A -> W -> Prop) us w :=
    if keep then
      match us with
      | [] => True
      | a :: rest => permit a x w /\
          forall y b mid fresh, advance m a x w (Returned (y,b)) mid ->
            release c x None mid fresh -> next rest fresh
      end
    else forall fresh, release c x None w fresh -> next us fresh.

  Fixpoint safe (task : code O) us w :=
    match task with
    | Done | Error _ => True
    | Positional x next => safe_temporary true x (safe next) us w
    | Skip next => match us with [] => True | _ :: rest => safe next rest w end
    | Lookup key keep miss hit => forall answer mid,
        get c key w (Returned answer) mid ->
        match answer with
        | None => safe miss us mid
        | Some x => safe_temporary keep x (safe hit) us mid
        end
    end.
End Scan.

Section Ordinary.
  Context {W O A Y E : Type}.
  Variable m : unit_model W O A Y E.
  Variable c : control W O E.

  Lemma unrestricted task us w : safe m c (λ _ _ _, True) task us w.
  Proof.
    revert us w. induction task as [|why|x next IH|next IH|key keep miss IH hit IH'];
      intros [|a us] w; simpl; try done; try by apply IH.
    all: try by split; last intros; apply IH.
    all: intros [x|] mid _; try by apply IH.
    all: destruct keep; simpl; try done; try by intros; apply IH'.
  Qed.
End Ordinary.
