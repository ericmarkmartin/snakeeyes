From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Text CodeNames
  Attributes AttributeHook Methods Lookup Interop.
From SnakeEyes.Palladium Require Import TailService DescriptorPlan DescriptorGraph FallbackHooks
  SavedGlobalModel GetterHeap GetterModel HookStackGraph.

Definition hooked_attrs : attribute_model hook_state nat nat nat := {|
  graph := hooked_heap;
  ancestors := λ _ _, [];
  descriptor := λ w d, DescriptorSlots
    (class_field (hooked_heap w) (λ _, []) d get_key)
    (class_field (hooked_heap w) (λ _, []) d set_key);
  plain_name := λ w _ name, payload access_strings w.1 name;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Lemma hooked_getters : getters_live hooked_attrs.
Proof. apply (class_getters_live hooked_attrs get_key). by intros. Qed.

Definition via_descriptor := descriptor_plan hooked_attrs 31 15.
Definition via_hooks := select_hooks hooked_attrs 26.
Lemma hook_targets name w : via_hooks w tt [2;name] = (26,Some (saved_hook w)).
Proof. done. Qed.

(* The successful descriptor path mutates only the owner class.
   The getter resolves its target in the same namespaces as before. *)
Lemma hooked_namespaces w :
  field_at (hooked_heap w) 21 target_key = namespace_read 21 w.1 12 ∧
  field_at (hooked_heap w) 20 target_key = namespace_read 20 w.1 12 ∧
  code_table (hooked_heap w) 9 0 17 (name_ids read_names) ∧
  code_table (hooked_heap w) 5 0 16 (name_ids target_names).
Proof.
  split; first done. split; first done. split.
  - by exists (global_plain [17;3]),(global_names [6]).
  - by exists (global_plain [16]),(global_names [12]).
Qed.

Lemma hooked_read w :
  via_descriptor w tt [2;6] =
    match w.1 with Installed _ => ForwardCall 4 [14;2;1] | Replaced => AnswerNow (Returned 13) end.
Proof. by destruct w as [[b|] count]. Qed.

Lemma hooked_error w :
  via_descriptor w tt [2;12] = AnswerNow (Raised 15) ∧
  via_descriptor w tt [2;2] = AnswerNow (Raised 31).
Proof. by split. Qed.

(* The generic missing-field instance 15 always matches. The exception
   raised by the getter at 7 may be an AttributeError or an unrelated
   error. Passing a non-string name raises a separate exception 31. *)
Definition catches_hook (accept : bool) e :=
  (Nat.eqb e 15 || (accept && Nat.eqb e 7))%bool.
Definition clear_hook (_ : nat) w t := t = after_hook_clear w.
Definition routed_subject (_ : hook_state) x := Nat.eqb x 2.
Definition hooked_base_api accept (calls : positional hook_state nat nat)
    : lookup_model hook_state nat nat := {|
  get := λ kind x name, match kind with
    | Attribute => generic_get (descriptor_runtime hooked_attrs 31 15 calls) x name
    | Item => λ _ _ _, False
    end;
  direct_lookup := λ _ _ _, None;
  is_missing := λ kind e, match kind with
    | Attribute => catches_hook accept e | Item => false end;
  clear_missing := clear_hook;
  discard_value := λ _ w t, t = w;
  report := λ _ w t, t = w
|}.
Definition hooked_model accept calls :=
  let base := hooked_base_api accept calls in
  hook_lookups (function_hooks hooked_attrs 26 base calls) base routed_subject.
