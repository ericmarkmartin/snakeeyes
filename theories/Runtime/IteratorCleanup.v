From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Protocol
  Iteration IteratorObjects IteratorDispatch Methods MethodProbe MethodIteration.

(* Object 2 initially returns a fresh non-iterator 6. Dropping 6
   replaces __iter__ on class 0. After the caller handles the error,
   the next attempt returns the receiver. Its __next__ raises a stop. *)
Inductive cursor_error := BadIterator | CursorStop.
Definition cursor_exception e := match e with BadIterator => 7 | CursorStop => 8 end.
Inductive cursor_phase := BeforeCall | HoldingInvalid | AfterRelease.
Inductive cursor_event :=
| CursorCall (f : nat) (args : list nat)
| FrameDrop (f : nat) (err : option cursor_error)
| FormatFault (obj : nat)
| CleanInvalid (obj : nat) (err : option cursor_error)
| ClearStop (e : cursor_error).

Record cleanup_world := CleanupWorld {
  current_phase : cursor_phase;
  cursor_events : list cursor_event
}.
Definition cleanup_start := CleanupWorld BeforeCall [].
Definition cleanup_record w event := CleanupWorld (current_phase w) (cursor_events w ++ [event]).
Definition iter_function phase := match phase with AfterRelease => 4 | _ => 3 end.
Definition cursor_type phase := ObjectRecord 1 (ClassBases [])
  {[iter_name := iter_function phase; next_name := 5]} [].
Definition cursor_object := ObjectRecord 0 Objects.Ordinary ∅ [].
Definition ordinary_object := ObjectRecord 1 Objects.Ordinary ∅ [].
Definition ordinary_class := ObjectRecord 1 (ClassBases []) ∅ [].
Definition cursor_base phase : object_heap nat :=
  <[0 := Some (cursor_type phase)]> (<[1 := Some ordinary_class]> (<[2 := Some cursor_object]>
    (gset_to_gmap (Some ordinary_object) ({[3;4;5;7;8;9]} : gset nat)))).
Definition cleanup_graph phase :=
  match phase with
  | BeforeCall => cursor_base phase
  | HoldingInvalid => <[6 := Some ordinary_object]> (cursor_base phase)
  | AfterRelease => <[6 := None]> (cursor_base phase)
  end.
Definition cleanup_attrs : attribute_model cleanup_world nat unit cursor_error := {|
  graph := λ w, cleanup_graph (current_phase w);
  ancestors := λ _ _, [];
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition cleanup_answer (f : nat) : api_result nat cursor_error :=
  match f with 3 => Returned 6 | 4 => Returned 2 | _ => Raised CursorStop end.
Definition cleanup_call w f args := CleanupWorld
  (if Nat.eqb f 3 then HoldingInvalid else current_phase w)
  (cursor_events w ++ [CursorCall f args]).
Definition cleanup_methods : method_model cleanup_world nat unit cursor_error := {|
  method_attrs := cleanup_attrs;
  direct_plan := λ _ _ _, Some FunctionDescriptor;
  call_function := λ f args w out after, out = cleanup_answer f /\ after = cleanup_call w f args;
  drop_target := λ t err w after, after = cleanup_record w (FrameDrop (method_function t) err)
|}.

Definition cleanup_features w x feature :=
  match feature with
  | NextSlot => bool_decide (find_special cleanup_attrs next_name w x ≠ None)
  | _ => false
  end.
Definition cleanup_objects : iterator_model cleanup_world nat cursor_error := {|
  features := cleanup_features;
  inspect := λ _ _, None;
  allocate := λ _ _ _ _, False;
  reject_source := λ _ w e after, e = BadIterator /\ after = w
|}.

Definition cleanup_policy : iterator_methods cleanup_world nat cursor_error := {|
  sequence_objects := cleanup_objects;
  none_value := 9;
  fail_iteration := λ why _ w e after, e = BadIterator /\ after = cleanup_record w
    (FormatFault (match why with InvalidIterator _ x | MissingIterator _ x => x end));
  absent_iteration_method := λ _ _ _ w e after, e = BadIterator /\ after = w;
  clear_iter_lookup := λ _ w after, after = w;
  drop_invalid := λ x err w after, after = CleanupWorld AfterRelease
    (cursor_events w ++ [CleanInvalid x err])
|}.

Definition cleanup_slot kind w x : option (iteration_handler unit) :=
  match kind, find_special cleanup_attrs iter_name w x with
  | Synchronous, Some _ => Some PythonIteration
  | _, _ => None
  end.
Definition cleanup_iterator := python_iteration cleanup_methods cleanup_policy
  cleanup_slot (λ _ _ _ _ _ _, False).
Definition cleanup_advance := selected_advance cleanup_methods cleanup_policy
  (λ _ _, @PythonIteration unit) (λ _ _ _ _ _, False).
Definition cursor_stops e := match e with CursorStop => true | BadIterator => false end.
Definition cleanup_dismiss e w after := after = cleanup_record w (ClearStop e).
Definition cleanup_next := iterator_next cleanup_advance cursor_stops cleanup_dismiss.

Definition released_function w f :=
  cleanup_record (cleanup_call w f [2]) (FrameDrop f (pending (cleanup_answer f))).
Definition invalid_return := released_function cleanup_start 3.
Definition type_error_set := cleanup_record invalid_return (FormatFault 6).
Definition cleanup_error := CleanupWorld AfterRelease
  (cursor_events type_error_set ++ [CleanInvalid 6 (Some BadIterator)]).
Definition cleanup_retry := released_function cleanup_error 4.
Definition stop_pending := released_function cleanup_retry 5.
Definition cleanup_complete := cleanup_record stop_pending (ClearStop CursorStop).

Lemma cleanup_initial_method :
  effect_at (python_iter cleanup_methods cleanup_policy 2) cleanup_start (Returned 6) invalid_return.
Proof.
  intros out after.
  have Hlookup : find_special cleanup_attrs iter_name cleanup_start 2 = Some 3 by done.
  have Htarget : direct_target cleanup_methods 3 2 cleanup_start = Some (Target 3 (Some 2)) by done.
  rewrite /python_iter (probe_direct cleanup_methods _ _ _ _ _ _ _ Hlookup Htarget).
  apply (cleanup_at _ _ _ _ _ (cleanup_call cleanup_start 3 [2])); by intros.
Qed.

Lemma invalid_cleanup :
  effect_at (validate_iterator cleanup_iterator Synchronous 6)
    invalid_return (Raised BadIterator) cleanup_error.
Proof.
  intros out after. rewrite /validate_iterator.
  have Hinvalid : iterator_valid cleanup_iterator Synchronous invalid_return 6 = false by done.
  rewrite Hinvalid. apply (cleanup_at _ _ _ _ _ type_error_set); last by intros.
  intros answer first. split.
  - by intros (e & -> & -> & ->).
  - intros [-> ->]. by exists BadIterator.
Qed.

Lemma cleanup_first :
  effect_at (get_iterator cleanup_iterator Synchronous 2)
    cleanup_start (Raised BadIterator) cleanup_error.
Proof.
  intros out after. rewrite get_iterator_exact.
  have Hchosen : iterator_choice cleanup_iterator Synchronous 2 cleanup_start =
    IterMethod PythonIteration by done.
  rewrite Hchosen /iterator_route.
  apply (chain_success_at _ _ 6 _ invalid_return); [exact cleanup_initial_method|exact invalid_cleanup].
Qed.

Lemma cleanup_second :
  effect_at (get_iterator cleanup_iterator Synchronous 2)
    cleanup_error (Returned 2) cleanup_retry.
Proof.
  have Hselected : effect_at (python_iter cleanup_methods cleanup_policy 2)
    cleanup_error (Returned 2) cleanup_retry.
  { intros out after.
    have Hlookup : find_special cleanup_attrs iter_name cleanup_error 2 = Some 4 by done.
    have Htarget : direct_target cleanup_methods 4 2 cleanup_error = Some (Target 4 (Some 2)) by done.
    rewrite /python_iter (probe_direct cleanup_methods _ _ _ _ _ _ _ Hlookup Htarget).
    apply (cleanup_at _ _ _ _ _ (cleanup_call cleanup_error 4 [2])); by intros. }
  intros out after. rewrite get_iterator_exact.
  have Hchosen : iterator_choice cleanup_iterator Synchronous 2 cleanup_error =
    IterMethod PythonIteration by done.
  rewrite Hchosen /iterator_route.
  apply (chain_success_at _ _ 2 _ cleanup_retry); [exact Hselected|by intros].
Qed.

Lemma cleanup_step :
  effect_at (cleanup_advance 2) cleanup_retry (Raised CursorStop) stop_pending.
Proof.
  change (effect_at (python_next cleanup_methods cleanup_policy 2)
    cleanup_retry (Raised CursorStop) stop_pending).
  apply chain_error_at. intros out after.
  have Hlookup : find_special cleanup_attrs next_name cleanup_retry 2 = Some 5 by done.
  have Htarget : direct_target cleanup_methods 5 2 cleanup_retry = Some (Target 5 (Some 2)) by done.
  rewrite /python_next_value (probe_direct cleanup_methods _ _ _ _ _ _ _ Hlookup Htarget).
  apply (cleanup_at _ _ _ _ _ (cleanup_call cleanup_retry 5 [2])); by intros.
Qed.

Lemma cleanup_done :
  effect_at (cleanup_next 2) cleanup_retry (Returned None) cleanup_complete.
Proof.
  intros out after. by rewrite /cleanup_next (next_at _ _ _ _ _ _ _ _ _ cleanup_step).
Qed.
