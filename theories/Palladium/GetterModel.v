From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Attributes
  Text CodeNames Interop GlobalLookup.
From SnakeEyes.Palladium Require Import DescriptorPlan DescriptorGraph SavedGlobalModel GetterHeap.

(* Both descriptor slots come from the class of the class attribute.
   The instance attribute is present throughout, including at entry. *)
Definition access_slots w d := DescriptorSlots
  (class_field (access_heap w) (λ _, []) d get_key)
  (class_field (access_heap w) (λ _, []) d set_key).

Definition access_model : attribute_model access_state nat nat nat := {|
  graph := access_heap;
  ancestors := λ _ _, [];
  descriptor := access_slots;
  plain_name := λ w _ name, payload access_strings w name;
  invoke_get := λ _ _ _ _ _ _, False;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Lemma access_getters : getters_live access_model.
Proof. apply (class_getters_live access_model get_key). by intros. Qed.

Lemma installed_data w :
  access_slots w 14 = DescriptorSlots (Some 4) (Some 19) ∧
  field_at (access_heap w) 2 read_key = Some 13 ∧
  class_field (access_heap w) (λ _, []) 2 read_key = Some (current_field w).
Proof. by split; last split. Qed.

Definition access_attrs := descriptor_runtime access_model 7 15.
Lemma access_read calls w r t :
  generic_get (access_attrs calls) 2 6 w r t <->
  match w with
  | Installed _ => calls 4 [14;2;1] w r t
  | Replaced => r = Returned 13 ∧ t = w
  end.
Proof.
  destruct (name_payload _ _ _ 0 6 read_key (proj1 (access_names w)) eq_refl)
    as [_ Hname].
  have Hkey : plain_name access_model w 2 6 = Some read_key := Hname.
  destruct (installed_data w) as (Hd & Hx & Hc). destruct w as [abort|].
  - apply (descriptor_method access_model 7 15 calls 2 6 read_key 14 4 shadow_record); first done.
    + change (select_read (access_slots (Installed abort))
        (class_field (access_heap (Installed abort)) (λ _, []) 2 read_key)
        (field_at (access_heap (Installed abort)) 2 read_key) = CallGetter 14 4).
      rewrite Hc Hx /current_field /select_read Hd. done.
    + done.
  - by rewrite /access_attrs -descriptor_action /descriptor_plan Hkey.
Qed.

Lemma access_errors calls w :
  effect_at (generic_get (access_attrs calls) 2 12) w (Raised 15) w ∧
  effect_at (generic_get (access_attrs calls) 2 2) w (Raised 7) w.
Proof.
  split; intros out t; rewrite /access_attrs -descriptor_action;
    destruct w; done.
Qed.

Definition access_answer {A} (v : A) w : api_result A nat :=
  match w with Installed true => Raised 7 | _ => Returned v end.
Definition namespace_read at_id w name :=
  match payload access_strings w name with
  | Some key => field_at (access_heap w) at_id key
  | None => None
  end.

(* The globals mapping misses. Looking up target in the builtins
   mapping replaces the class attribute before returning Echo or
   raising. Both outcomes commit the edit. *)
Definition access_globals name : effect access_state (option nat) nat :=
  λ w, succeed (namespace_read 21 w name) w.
Definition access_builtins name : effect access_state (option nat) nat :=
  λ w r t, r = access_answer (namespace_read 20 w name) w ∧ t = Replaced.
Definition access_target :=
  resolve_name access_globals access_builtins (λ _ w e t, e = 15 ∧ t = w).

Lemma access_target_at w :
  effect_at (access_target 12) w (access_answer 8 w) Replaced.
Proof.
  destruct (name_payload _ _ _ 0 12 target_key (proj2 (access_names w)) eq_refl)
    as [_ Hname].
  have Hglobal : effect_at (access_globals 12) w (Returned None) w.
  { intros r t. by rewrite /access_globals /namespace_read Hname. }
  have Hbuiltins : effect_at (access_builtins 12) w (access_answer (Some 8) w) Replaced.
  { intros r t. by rewrite /access_builtins /namespace_read Hname. }
  destruct w as [[|]|]; try by apply (builtin_value _ _ _ _ _ _ _ _ Hglobal Hbuiltins).
  intros r t. unfold access_target, resolve_name.
  rewrite (missed_at _ _ _ _ _ _ _ Hglobal). apply lookup_error_at. exact Hbuiltins.
Qed.
