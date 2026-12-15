From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Protocol Iteration.
Local Open Scope Z_scope.

Inductive source (O : Type) :=
| ByIndex (seq : O)
| ByCall (callable sentinel : O).
Arguments ByIndex {O} _.
Arguments ByCall {O} _ _.

(* Active cursors keep strong references to their source objects.
   Once exhausted, no further call into the source is possible. *)
Inductive cursor (O : Type) :=
| AtIndex (seq : O) (index : Z)
| Until (callable sentinel : O)
| Exhausted.
Arguments AtIndex {O} _ _.
Arguments Until {O} _ _.
Arguments Exhausted {O}.

Definition initial_cursor {O} (src : source O) :=
  match src with
  | ByIndex seq => AtIndex seq 0
  | ByCall fn stop => Until fn stop
  end.

Record iterator_model (W O E : Type) := {
  features : W -> O -> capability -> bool;
  inspect : W -> O -> option (cursor O);
  allocate : cursor O -> W -> api_result O E -> W -> Prop;
  reject_source : O -> W -> E -> W -> Prop
}.
Arguments features {W O E} _.
Arguments inspect {W O E} _.
Arguments allocate {W O E} _.
Arguments reject_source {W O E} _.

Section Creation.
  Context {W O E : Type}.
  Variable m : iterator_model W O E.

  Definition create_iterator (src : source O) w (out : api_result O E) after :=
    let initial := initial_cursor src in
    if match src with
       | ByIndex seq => supports CheckSequence (features m w seq)
       | ByCall _ _ => true
       end
    then allocate m initial w out after /\
      match out with
      | Returned it =>
          inspect m w it = None /\ inspect m after it = Some initial /\
          supports CheckIterator (features m after it) = true
      | Raised _ => True
      end
    else match src with
      | ByIndex seq => exists e, out = Raised e /\ reject_source m seq w e after
      | ByCall _ _ => False
      end.

  Lemma created_cursor src w it after :
    create_iterator src w (Returned it) after ->
    inspect m after it = Some (initial_cursor src) /\
    supports CheckIterator (features m after it) = true.
  Proof.
    unfold create_iterator. destruct src as [seq|fn stop]; simpl.
    - destruct (negb (features m w seq DictFamily) && features m w seq SequenceItem)%bool.
      + intros [_ [_ H]]. exact H.
      + intros [e [H _]]. discriminate.
    - intros [_ [_ H]]. exact H.
  Qed.
End Creation.

(* These operations define the two built-in next slots, independently
   of the public next and send entry points. Each effect can re-enter
   the runtime. Clearing an iterator drops its remaining source roots. *)
Record cursor_effects (W O E : Type) := {
  item_at : O -> Z -> W -> api_result O E -> W -> Prop;
  overflow : W -> E -> W -> Prop;
  index_error : E -> bool;
  stop_error : E -> bool;
  increment : O -> W -> W -> Prop;
  no_args : O -> W -> api_result O E -> W -> Prop;
  equal : O -> O -> W -> api_result bool E -> W -> Prop;
  dismiss : E -> W -> W -> Prop;
  clear : O -> W -> W -> Prop;
  drop : O -> option E -> W -> W -> Prop
}.
Arguments item_at {W O E} _.
Arguments overflow {W O E} _.
Arguments index_error {W O E} _.
Arguments stop_error {W O E} _.
Arguments increment {W O E} _.
Arguments no_args {W O E} _.
Arguments equal {W O E} _.
Arguments dismiss {W O E} _.
Arguments clear {W O E} _.
Arguments drop {W O E} _.

Section Steps.
  Context {W O E : Type}.
  Variable m : iterator_model W O E.
  Variable fx : cursor_effects W O E.
  Variable max : Z.
  Variable it : O.
  Local Notation result := (api_result (option O) E).

  Definition finish w after :=
    clear fx it w after /\ inspect m after it = Some Exhausted.

  Definition suppress e w (out : result) after :=
    exists mid, dismiss fx e w mid /\ finish mid after /\ out = Returned None.

  (* Use the position after the callback. __getitem__ can change the
     iterator's position, or even exhaust it, before returning an item. *)
  Definition bump w after :=
    increment fx it w after /\
    match inspect m w it with
    | Some (AtIndex seq i) =>
        0 <= i < max /\ inspect m after it = Some (AtIndex seq (i+1))
    | Some Exhausted => inspect m after it = Some Exhausted
    | _ => False
    end.

  Definition index_step seq n w (out : result) after :=
    if Z.eqb n max then exists e, overflow fx w e after /\ out = Raised e
    else exists r mid, item_at fx seq n w r mid /\
      match r with
      | Returned x => bump mid after /\ out = Returned (Some x)
      | Raised e =>
          if (index_error fx e || stop_error fx e)%bool
          then suppress e mid out after
          else after = mid /\ out = Raised e
      end.

  (* Sentinel equality tests put the sentinel on the left. A comparison
     exception stays pending while the temporary reference is released.
     This also covers StopIteration raised by equality itself. *)
  Definition compare_step sentinel x w (out : result) after :=
    exists r mid, equal fx sentinel x w r mid /\
    match r with
    | Returned false => after = mid /\ out = Returned (Some x)
    | Returned true =>
        exists cleared, finish mid cleared /\ drop fx x None cleared after /\ out = Returned None
    | Raised e => drop fx x (Some e) mid after /\ out = Raised e
    end.

  Definition call_step fn w (out : result) after :=
    exists r mid, no_args fx fn w r mid /\
    match r with
    | Returned x =>
        match inspect m mid it with
        | Some (Until _ sentinel) => compare_step sentinel x mid out after
        | Some Exhausted => drop fx x None mid after /\ out = Returned None
        | _ => False
        end
    | Raised e =>
        if stop_error fx e then suppress e mid out after
        else after = mid /\ out = Raised e
    end.

  Definition cursor_next w (out : result) after :=
    match inspect m w it with
    | Some (AtIndex seq n) => index_step seq n w out after
    | Some (Until fn _) => call_step fn w out after
    | Some Exhausted => after = w /\ out = Returned None
    | None => False
    end.

  Lemma exhausted_next w out after :
    inspect m w it = Some Exhausted -> cursor_next w out after ->
    after = w /\ out = Returned None.
  Proof. intros H. unfold cursor_next. now rewrite H. Qed.

  Lemma index_yield seq n w x after :
    inspect m w it = Some (AtIndex seq n) ->
    (forall mid, item_at fx seq n w (Returned x) mid -> inspect m mid it = Some (AtIndex seq n)) ->
    cursor_next w (Returned (Some x)) after ->
    inspect m after it = Some (AtIndex seq (n+1)).
  Proof.
    intros Hseq Hstable. unfold cursor_next. rewrite Hseq. unfold index_step.
    destruct (Z.eqb n max); [intros [e [_ H]]; discriminate|].
    intros ([y|e] & mid & Hlookup & H).
    - destruct H as [[_ Hb] He]. inversion He; subst. rewrite (Hstable _ Hlookup) in Hb. tauto.
    - destruct (index_error fx e || stop_error fx e)%bool.
      + destruct H as (u & _ & _ & He). discriminate.
      + destruct H as [_ He]. discriminate.
  Qed.

  Lemma stopped_call w fn sentinel e mid out after :
    inspect m w it = Some (Until fn sentinel) ->
    (forall r u, no_args fx fn w r u -> r = Raised e /\ u = mid) ->
    stop_error fx e = true -> cursor_next w out after ->
    out = Returned None /\ inspect m after it = Some Exhausted.
  Proof.
    intros Hfn Hcall Hstop. unfold cursor_next. rewrite Hfn.
    intros (r & u & Hr & H). destruct (Hcall _ _ Hr) as [-> ->].
    rewrite Hstop in H. destruct H as (v & _ & [_ Hdone] & Hout). auto.
  Qed.
End Steps.
