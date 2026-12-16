From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop
  CallStack Participants CallExecution.
From SnakeEyes.Palladium Require Import ParticipantSum TailService.

(* A read-only dispatch profile. Plain names use the runtime's class
   and instance lookup. The effective getter is an actual callable,
   invoked with the descriptor, receiver and dynamic owner class.
   Invalid inputs and misses have separate reserved errors. *)
Section Protocol.
  Context {W : Type} `{Countable Id}.
  Variable model : attribute_model W Id Id Id.
  Variable invalid missing : Id.
  Local Notation h w := (graph model w).

  Definition getter_request w g d x : tail_decision Id Id :=
    match h w !! x with
    | Some (Some record) => ForwardCall g [d;x;class_id record]
    | _ => AnswerNow (Raised invalid)
    end.

  Definition descriptor_plan w (_ : unit) (raw : list Id) : tail_decision Id Id :=
    match raw with
    | [x;name] =>
        match plain_name model w x name with
        | None => AnswerNow (Raised invalid)
        | Some key =>
            match read_route_at model w x key with
            | ReadValue y => AnswerNow (Returned y)
            | CallGetter d g => getter_request w g d x
            | MissingAttribute => AnswerNow (Raised missing)
            end
        end
    | _ => AnswerNow (Raised invalid)
    end.

  (* Install the calls of the linked machine after defining its
     participant. The write protocol is inherited unchanged. *)
  Definition descriptor_runtime (calls : positional W Id Id) : attribute_model W Id Id Id := {|
    graph := graph model;
    ancestors := ancestors model;
    descriptor := descriptor model;
    plain_name := plain_name model;
    invoke_get := λ g d x w, tail_action calls (getter_request w g d x) w;
    invoke_set := invoke_set model;
    no_field := λ _ _ w err t, err = missing ∧ t = w;
    change_field := change_field model;
    drop_replaced := drop_replaced model;
    general_read := λ _ _ w r t, r = Raised invalid ∧ t = w;
    general_write := general_write model
  |}.

  Lemma descriptor_action calls x name w r t :
    tail_action calls (descriptor_plan w tt [x;name]) w r t <->
      generic_get (descriptor_runtime calls) x name w r t.
  Proof.
    change (tail_action calls (descriptor_plan w tt [x;name]) w r t <-> match plain_name model w x name with
      | None => r = Raised invalid ∧ t = w
      | Some key => match read_route_at model w x key with
        | ReadValue y => r = Returned y ∧ t = w
        | CallGetter d g => tail_action calls (getter_request w g d x) w r t
        | MissingAttribute => ∃ err, r = Raised err ∧ err = missing ∧ t = w
        end
      end).
    unfold descriptor_plan. destruct (plain_name model w x name) as [key|]; last done.
    destruct (read_route_at model w x key); try done.
    cbn [tail_action]. naive_solver.
  Qed.

  Lemma descriptor_method calls x name key d g c w r t :
    plain_name model w x name = Some key ->
    read_route_at model w x key = CallGetter d g ->
    object_at (h w) x c ->
    generic_get (descriptor_runtime calls) x name w r t <->
      calls g [d;x;class_id c] w r t.
  Proof.
    intros Hkey Hroute Hx. unfold object_at in Hx.
    by rewrite -descriptor_action /descriptor_plan Hkey Hroute /getter_request Hx.
  Qed.

  Context {Frame Native C K : Type}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable member : participant_embedding (tail_service descriptor_plan) (program_part p).
  Local Notation m := (stack_semantics p).
  Local Notation runtime := (descriptor_runtime (call m)).

  Theorem descriptor_entry service x name w r t :
    select p service [x;name] w = member_label member tt ->
    call m service [x;name] w r t <-> generic_get runtime x name w r t.
  Proof.
    intros Hsel. rewrite (selected_tail descriptor_plan p member tt _ _ _ Hsel). apply descriptor_action.
  Qed.
End Protocol.
