From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine
  ExpressionEval ExpressionEffects Block Flow FlowCompiler
  StatementSlots StatementAssign Statements StatementRaise NestedCatch NestedCatchRuns
  CatchHeap CatchProgram CatchCalls NestedCatchProgram AssignProgram AssignTrace
  StoredRelease StoredExecution StoredWrite StoredForward StoredSelect StoredPlan.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition write_rules : Forwarding.rules (Id:=nat) :=
  <[(8,1):=Forwarding.Argument 0]>(<[(14,1):=Forwarding.NoSuccess]>∅).

(* Echo returns its argument. The other registered callable raises
   and can mutate the context. Nothing is promised at other arities. *)
Lemma checked_forwarding s : Forwarding.runtime_fact write_rules (effective s).
Proof.
  intros f xs w x t Hcall. unfold write_rules.
  destruct xs as [|v [|u rest]]; cbn [List.length].
  - rewrite !lookup_insert_ne; [by rewrite lookup_empty|congruence|congruence].
  - apply (checked_call s f v w) in Hcall as [He _].
    unfold call_answer in He. case_bool_decide as Hf.
    + subst f. rewrite lookup_insert. by injection He as ->.
    + by destruct (visible_handler s).
  - rewrite !lookup_insert_ne; [by rewrite lookup_empty|congruence|congruence].
Qed.

(* A failed transform leaves current alone. A failure in use occurs
   after the old current has already been released. *)
Definition write_needs c :=
  match failure_at c with
  | InTransform => [13]
  | _ => if initially_same c then [13] else [6;13]
  end.

Theorem prepared_write c :
  prepare_slots write_block write_hints write_rules (saved_inputs c) =
    Some (write_try,write_needs c).
Proof. by destruct c as [[] [] []]; vm_compute. Qed.

Theorem chosen_write c :
  select_storage write_block write_hints write_rules (write_needs c) (saved_inputs c) =
    Some (StoreSlots write_try).
Proof. exact (proj1 (prepared_minimal _ _ _ _ _ _ (prepared_write c))). Qed.

Theorem chosen_write_safe c w :
  guards_write (write_needs c) (saved_inputs c) w.
Proof.
  exact (proj2 (selected_slots _ _ _ _ _ effective checked_context inactive_unavailable
    catch_model caught _ (checked_forwarding _) (chosen_write c)) w).
Qed.

Definition plan_write pins c :=
  select_storage write_block write_hints write_rules pins (saved_inputs c).
Example same_object : plan_write [13] (WriteCase NoFailure false true) = Some (StoreSlots write_try).
Proof. by vm_compute. Qed.
Example early_failure : plan_write [13] (WriteCase InTransform false false) = Some (StoreSlots write_try).
Proof. by vm_compute. Qed.
Example late_failure : plan_write [13] (WriteCase InUse false false) = Some (KeepLexical write_routes).
Proof. by vm_compute. Qed.
Example last_owner : plan_write [13] cleanup_case = Some (KeepLexical write_routes).
Proof. by vm_compute. Qed.

(* No assumption about the missing callback or release service is
   needed if the unmodified lexical code is selected. *)
Lemma rejected_cleanup mode w post :
  evaluate_block (effective caught) mode write_block (saved_inputs cleanup_case) w post <->
    run_routes (effective caught) (λ _,None) catch_table mode write_routes
      (body_inputs (saved_inputs cleanup_case)) w post.
Proof.
  exact (selection_sound _ _ _ _ _ effective checked_context inactive_unavailable catch_model
    caught record_drop (λ _,None) (KeepLexical write_routes) mode w post last_owner I).
Qed.

Example no_rule_available :
  select_storage write_block write_hints ∅ [6;13] (saved_inputs cleanup_case) =
    Some (KeepLexical write_routes).
Proof. by vm_compute. Qed.
Example must_read_saved :
  select_storage write_block ("saved"::write_hints) write_rules [6;13] (saved_inputs cleanup_case) =
    Some (KeepLexical write_routes).
Proof. by vm_compute. Qed.

(* The second argument to the outer callable is itself a call.
   Its summary is checked after the two inner operands. *)
Example nested_call_identity :
  Forwarding.predict (<[(24,2):=Forwarding.Argument 1]>write_rules) catch_table
    (body_inputs [24;31;8;13])
    [ReadLocal 0; ReadLocal 1; ReadLocal 2; ReadLocal 3; InvokeObject 1; InvokeObject 2] [] =
    Forwarding.Known (ObjectValue 13).
Proof. by vm_compute. Qed.
