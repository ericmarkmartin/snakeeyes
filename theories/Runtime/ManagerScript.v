From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result ContextManager Methods ManagerProfile.

Definition reply_id {Id} (out : api_result Id Id) :=
  match out with Returned x | Raised x => x end.

Definition reserved_failure {A Id} (pool : list Id) (out : api_result A Id) :=
  match out with Returned _ => True | Raised e => e ∈ pool end.

(* A total callback language for exercising the protocol. The body
   overwrites the selected owner's __exit__ field and can then fail.
   Enter and exit receive the decoded target, including any implicit
   receiver. The exit result can itself fail truth conversion. *)
Record manager_script (Id : Type) := ManagerScript {
  callback_pool : list Id;
  edit_owner : Id;
  edit_value : Id;
  enter_reply : method_target Id -> api_result Id Id;
  body_reply : Id -> api_result unit Id;
  exit_reply : method_target Id -> exit_arguments Id Id -> api_result Id Id;
  truth_reply : Id -> Id -> api_result bool Id;
  enter_reserved : ∀ t, reply_id (enter_reply t) ∈ callback_pool;
  body_reserved : ∀ x, reserved_failure callback_pool (body_reply x);
  exit_reserved : ∀ t args, reply_id (exit_reply t args) ∈ callback_pool;
  truth_reserved : ∀ e x, reserved_failure callback_pool (truth_reply e x)
}.
Arguments callback_pool {Id} _.
Arguments edit_owner {Id} _.
Arguments edit_value {Id} _.
Arguments enter_reply {Id} _.
Arguments body_reply {Id} _.
Arguments exit_reply {Id} _.
Arguments truth_reply {Id} _.
Arguments enter_reserved {Id} _.
Arguments body_reserved {Id} _.
Arguments exit_reserved {Id} _.
Arguments truth_reserved {Id} _.

Section Script.
  Context `{Countable Id}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Local Notation owner := (edit_owner script).
  Local Notation key := (method_name ExitMethod).
  Implicit Types (h : object_heap Id) (x : Id).

  Definition edit_exit h :=
    match h !! owner with
    | Some (Some d) => <[owner := Some (put_attribute d key (edit_value script))]> h
    | _ => h
    end.

  Lemma edit_exit_present h d :
    object_at h owner d ->
    object_at (edit_exit h) owner (put_attribute d key (edit_value script)).
  Proof. intros Hd. by rewrite /edit_exit Hd /object_at lookup_insert_eq. Qed.

  Lemma edit_exit_other h x :
    owner ≠ x -> edit_exit h !! x = h !! x.
  Proof.
    intros Hne. rewrite /edit_exit. destruct (h !! owner) as [[d|]|]; try done.
    by rewrite lookup_insert_ne.
  Qed.

  Definition enter_event h x := enter_reply script (stored_target policy h x).
  Definition exit_event h (a : Id * exit_arguments Id Id) :=
    exit_reply script (stored_target policy h a.1) a.2.
  Definition script_enter x h out after := out = enter_event h x ∧ after = h.
  Definition script_exit x args h out after := out = exit_event h (x,args) ∧ after = h.
  Definition script_test e x h out after := out = truth_reply script e x ∧ after = h.
  Definition script_body x h out after := out = body_reply script x ∧ after = edit_exit h.

  Context `{!Infinite Id}.
  Definition script_model := graph_manager policy script_enter script_exit script_test.
End Script.
