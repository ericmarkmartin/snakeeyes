From SnakeEyes.Runtime Require Import Result Protocol Iteration IteratorObjects.

(* Yield and termination both carry an object. An exception carries
   neither, even if the exception itself happens to be an iterator. *)
Inductive send_kind := Yielded | Completed.
Definition send_result O E := api_result (send_kind * O) E.

Record send_model (W O E : Type) := {
  none_object : O;
  same_identity : forall x y : O, {x = y} + {x <> y};
  capabilities : W -> O -> capability -> bool;
  has_send : W -> O -> bool;
  invoke_send : O -> O -> W -> send_result O E -> W -> Prop;
  advance : O -> W -> api_result (option O) E -> W -> Prop;
  call_method : O -> O -> W -> api_result O E -> W -> Prop;
  is_stop : E -> bool;
  stop_value : E -> W -> O;
  (* Retain the value before releasing the exception and its traceback.
     Cleanup can call user code. *)
  take_stop : E -> W -> O -> W -> Prop
}.
Arguments none_object {W O E} _.
Arguments same_identity {W O E} _.
Arguments capabilities {W O E} _.
Arguments has_send {W O E} _.
Arguments invoke_send {W O E} _.
Arguments advance {W O E} _.
Arguments call_method {W O E} _.
Arguments is_stop {W O E} _.
Arguments stop_value {W O E} _.
Arguments take_stop {W O E} _.

Section Send.
  Context {W O E : Type}.
  Variable m : send_model W O E.

  Definition use_next it arg w :=
    if same_identity m arg (none_object m)
    then supports CheckIterator (capabilities m w it) else false.

  (* A normal method cannot return the raw NULL-with-no-error sentinel
     available to an iterator's next slot. *)
  Definition fallback_send it arg w raw mid :=
    if use_next it arg w then advance m it w raw mid else
    match raw with
    | Returned (Some item) => call_method m it arg w (Returned item) mid
    | Returned None => False
    | Raised e => call_method m it arg w (Raised e) mid
    end.

  Definition finish_send (raw : api_result (option O) E) mid (out : send_result O E) after :=
    match raw with
    | Returned (Some item) => out = Returned (Yielded, item) /\ after = mid
    | Returned None => out = Returned (Completed, none_object m) /\ after = mid
    | Raised e =>
        if is_stop m e then
          let value := stop_value m e mid in
          out = Returned (Completed, value) /\ take_stop m e mid value after
        else out = Raised e /\ after = mid
    end.

  (* am_send supplies the complete result directly. Only the fallback
     normalizes StopIteration and silent exhaustion. *)
  Definition send_call it arg w out after :=
    if has_send m w it then invoke_send m it arg w out after else
    exists raw mid, fallback_send it arg w raw mid /\ finish_send raw mid out after.

  Lemma send_none it w out after :
    has_send m w it = false ->
    supports CheckIterator (capabilities m w it) = true ->
    send_call it (none_object m) w out after <->
    exists raw mid, advance m it w raw mid /\ finish_send raw mid out after.
  Proof.
    intros Hslot Hiter. unfold send_call, fallback_send, use_next.
    rewrite Hslot, Hiter. destruct (same_identity m (none_object m) (none_object m)); [split; trivial | contradiction].
  Qed.

  Lemma send_return_value it w e mid out after :
    has_send m w it = false ->
    supports CheckIterator (capabilities m w it) = true ->
    (forall raw final, advance m it w raw final -> raw = Raised e /\ final = mid) ->
    is_stop m e = true ->
    send_call it (none_object m) w out after ->
    out = Returned (Completed, stop_value m e mid) /\
    take_stop m e mid (stop_value m e mid) after.
  Proof.
    intros Hslot Hiter Hadvance Hstop Hsend. apply (send_none _ _ _ _ Hslot Hiter) in Hsend.
    destruct Hsend as (raw & final & Hrun & Hdone). destruct (Hadvance _ _ Hrun) as [-> ->].
    unfold finish_send in Hdone. now rewrite Hstop in Hdone.
  Qed.

  (* Relate the two APIs when they use the very same next slot. They
     agree on the item or error. On StopIteration the cleanup operations
     can have different effects since only send keeps the return value. *)
  Lemma next_and_send it w item err after out final release :
    has_send m w it = false ->
    supports CheckIterator (capabilities m w it) = true ->
    (forall r u s v, advance m it w r u -> advance m it w s v -> r = s /\ u = v) ->
    next_call (advance m) (is_stop m) release it w item err after ->
    send_call it (none_object m) w out final ->
    match out with
    | Returned (Yielded, y) => item = Some y /\ err = None /\ after = final
    | Returned (Completed, _) => item = None /\ err = None
    | Raised e => item = None /\ err = Some e /\ after = final
    end.
  Proof.
    intros Hslot Hiter Hknown Hnext Hsend. apply (send_none _ _ _ _ Hslot Hiter) in Hsend.
    destruct Hsend as (raw & mid & Hraw & Hfinish).
    destruct Hnext as [v u H|e u a H He Hr|e u H He];
      destruct (Hknown _ _ _ _ H Hraw) as [<- <-]; simpl in Hfinish.
    - destruct v; destruct Hfinish as [-> ->]; auto.
    - rewrite He in Hfinish. destruct Hfinish as [-> _]. auto.
    - rewrite He in Hfinish. destruct Hfinish as [-> ->]. auto.
  Qed.
  (* Stopping inside a callable iterator differs from raising directly
     out of the next slot. That iterator has already consumed the stop
     exception and released its sources before send sees exhaustion. *)
  Lemma send_stopped_callable constructors fx max it fn sentinel w e mid out after :
    has_send m w it = false ->
    supports CheckIterator (capabilities m w it) = true ->
    inspect constructors w it = Some (Until fn sentinel) ->
    (forall r u, advance m it w r u -> cursor_next constructors fx max it w r u) ->
    (forall r u, no_args fx fn w r u -> r = Raised e /\ u = mid) ->
    stop_error fx e = true ->
    send_call it (none_object m) w out after ->
    out = Returned (Completed, none_object m) /\ inspect constructors after it = Some Exhausted.
  Proof.
    intros Hslot Hiter Hcursor Hnext Hcall Hstop Hsend.
    apply (send_none _ _ _ _ Hslot Hiter) in Hsend.
    destruct Hsend as (r & u & Hr & Hfinish).
    destruct (stopped_call _ _ _ _ _ _ _ _ _ _ _ Hcursor Hcall Hstop (Hnext _ _ Hr))
      as [-> Hdone].
    destruct Hfinish as [-> ->]. auto.
  Qed.
End Send.
