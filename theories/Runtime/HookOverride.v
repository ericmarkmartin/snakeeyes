From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Lookup
  Methods AttributeHook.

(* Receiver 2's primary method 3 replaces descriptor 4 on class 0 with
   function 5, then raises AttributeError. Binding 4 after clearing the
   error yields a callable 8. It receives only the name 6. *)
Inductive hook_phase := HookInstalled | HookReplaced | HookRetired.
Inductive hook_event :=
| HookCall (f : nat) (args : list nat)
| DropTarget (f : nat) (err : option unit)
| DropDescriptor (d : nat) (err : option unit)
| ClearAttribute
| BindHook (d x : nat).

Record hook_world := HookWorld {
  hook_stage : hook_phase;
  hook_events : list hook_event
}.

Definition hook_start := HookWorld HookInstalled [].
Definition hook_record w event := HookWorld (hook_stage w) (hook_events w ++ [event]).
Definition old_or_new phase := match phase with HookInstalled => 4 | _ => 5 end.
Definition hook_meta := ObjectRecord 1 (ClassBases []) ∅ [].
Definition hook_type stage :=
  put_attribute (put_attribute hook_meta getattribute_name 3) getattr_name (old_or_new stage).
Definition hook_subject := ObjectRecord 0 Objects.Ordinary ∅ [].
Definition hook_object := ObjectRecord 1 Objects.Ordinary ∅ [].
Definition old_hook := put_attribute (ObjectRecord 9 Objects.Ordinary ∅ []) [] 8.
(* The three extra objects 10, 11 and 12 are a native callable, a
   Python callable, and its code in the nested relay example. The
   explicit stack also uses 13 and 14 for the caller and its code,
   and 15 for the echo extension. *)
Definition hook_graph phase : object_heap nat :=
  <[0 := Some (hook_type phase)]> (<[1 := Some hook_meta]> (<[2 := Some hook_subject]>
  (<[9 := Some hook_meta]> (<[4 := match phase with HookRetired => None | _ => Some old_hook end]>
    (gset_to_gmap (Some hook_object) ({[3;5;6;7;8;10;11;12;13;14;15]} : gset nat)))))).

Definition hook_attrs : attribute_model hook_world nat unit unit := {|
  graph := λ w, hook_graph (hook_stage w);
  ancestors := λ _ _, [];
  descriptor := λ _ d, DescriptorSlots (if Nat.eqb d 4 then Some tt else None) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d x w out after, out = Returned 8 /\ after = hook_record w (BindHook d x);
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition hook_answer (f : nat) : api_result nat unit :=
  match f with 8 => Returned 6 | 5 => Returned 2 | _ => Raised tt end.
Definition hook_invoke w f args := HookWorld
  (match f, hook_stage w with 3, HookInstalled => HookReplaced | _, stage => stage end)
  (hook_events w ++ [HookCall f args]).
Definition hook_release w d err := HookWorld
  (match d, hook_stage w with 4, HookReplaced => HookRetired | _, stage => stage end)
  (hook_events w ++ [DropDescriptor d err]).

Definition switching_methods : method_model hook_world nat unit unit := {|
  method_attrs := hook_attrs;
  direct_plan := λ _ d _, if Nat.eqb d 4 then None else Some FunctionDescriptor;
  call_function := λ f args w out after, out = hook_answer f /\ after = hook_invoke w f args;
  drop_target := λ t err w after, after = hook_record w (DropTarget (method_function t) err)
|}.

Definition switching_hooks : attribute_hooks hook_world nat unit unit := {|
  hook_methods := switching_methods;
  default_wrapper := λ _ _, false;
  default_probe := λ _ _ _ _ _, False;
  missing_primary := λ _ _ _ _, False;
  release_hook := λ d err w after, after = hook_release w d err
|}.
Definition plain_hooks : lookup_model hook_world nat unit := {|
  get := λ _ _ _ _ _ _, False;
  direct_lookup := λ _ _ _, None;
  is_missing := λ _ _, true;
  clear_missing := λ _ w after, after = hook_record w ClearAttribute;
  discard_value := λ _ w after, after = w;
  report := λ _ w after, after = w
|}.
Definition switching_lookup := hook_lookups switching_hooks plain_hooks (λ _ x, Nat.eqb x 2).
Definition hook_primary_phase w := hook_record (hook_invoke w 3 [2;6]) (DropTarget 3 (Some tt)).
Definition hook_cleared w := hook_record (hook_release (hook_primary_phase w) 3 (Some tt)) ClearAttribute.
Definition hook_bound := hook_record (hook_cleared hook_start) (BindHook 4 2).
Definition hook_returned := hook_record (hook_invoke hook_bound 8 [6]) (DropTarget 8 None).
Definition hook_first := hook_release hook_returned 4 None.
Definition hook_second := hook_release
  (hook_record (hook_invoke (hook_cleared hook_first) 5 [2;6]) (DropTarget 5 None)) 5 None.

Lemma switching_primary w :
  effect_at (primary_probe switching_hooks plain_hooks 2 6) w (Returned None) (hook_cleared w).
Proof.
  eapply (primary_missing _ _ _ _ w 3 tt (hook_primary_phase w)
    (hook_release (hook_primary_phase w) 3 (Some tt))).
  - by destruct w as [[] events].
  - done.
  - have Hdirect : direct_target switching_methods 3 2 w = Some (Target 3 (Some 2))
      by destruct w as [[] events].
    intros out after. rewrite (direct_call switching_methods [6] 3 2 w out after
      (Target 3 (Some 2)) Hdirect).
    eapply (cleanup_at _ _ _ _ _ (hook_invoke w 3 [2;6])); by intros.
  - by intros.
  - done.
  - by intros.
Qed.

Lemma switching_bind :
  effect_at (prepare_target switching_methods 4 2) (hook_cleared hook_start)
    (Returned (Target 8 None)) hook_bound.
Proof.
  change (effect_at (chain (descriptor_value hook_attrs 4 2) (λ f, succeed (Target f None)))
    (hook_cleared hook_start) (Returned (Target 8 None)) hook_bound).
  eapply (chain_success_at _ _ 8 _ hook_bound); by intros.
Qed.

Lemma first_hook :
  effect_at (get switching_lookup Attribute 2 6) hook_start (Returned 6) hook_first.
Proof.
  intros out after. change (hook_read switching_hooks plain_hooks 2 6 hook_start out after <->
    out = Returned 6 /\ after = hook_first).
  rewrite (fallback_on_miss switching_hooks plain_hooks 4 2 6 hook_start _ _ _
    (eq_refl _) (switching_primary hook_start)).
  eapply (cleanup_at _ _ _ _ _ hook_returned); last by intros.
  eapply chain_success_at; first exact switching_bind.
  eapply (cleanup_at _ _ _ _ _ (hook_invoke hook_bound 8 [6])); by intros.
Qed.

Lemma second_hook :
  effect_at (get switching_lookup Attribute 2 6) hook_first (Returned 2) hook_second.
Proof.
  intros out after. change (hook_read switching_hooks plain_hooks 2 6 hook_first out after <->
    out = Returned 2 /\ after = hook_second).
  rewrite (fallback_on_miss switching_hooks plain_hooks 5 2 6 hook_first _ _ _
    (eq_refl _) (switching_primary hook_first)).
  eapply (cleanup_at _ _ _ _ _ (hook_record (hook_invoke (hook_cleared hook_first) 5 [2;6])
    (DropTarget 5 None))); last by intros.
  intros v last. rewrite (direct_call switching_methods [6] 5 2 _ v last
    (Target 5 (Some 2)) (eq_refl _)).
  eapply (cleanup_at _ _ _ _ _ (hook_invoke (hook_cleared hook_first) 5 [2;6])); by intros.
Qed.
