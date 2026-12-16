From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Text Metadata
  CodeNames Attributes Interop NativeExamples.

Local Open Scope string_scope.

(* A property supplies the next callable. The countdown belongs to
   the descriptor, not to the evaluator. Endless does not have a
   terminating base case. BadCall attempts to call the name itself,
   so the final callee aliases a literal protected by every frame. *)
Inductive leaf_action := CallEcho | BadCall.
Inductive descent := Endless | Countdown (remaining : nat) (leaf : leaf_action).
Definition leaf_value leaf := match leaf with CallEcho => 8 | BadCall => 6 end.
Definition leaf_result leaf : api_result nat nat :=
  match leaf with CallEcho => Returned 2 | BadCall => Raised 7 end.
Definition next_callable w :=
  match w with Countdown 0 leaf => leaf_value leaf | _ => 3 end.
Definition after_getter w :=
  match w with Countdown (S n) leaf => Countdown n leaf | _ => w end.

Definition next_key := Metadata.ascii "next".
Definition next_names : code_names nat := [(6,next_key)].
Definition next_strings : text_model descent nat nat := {|
  payload := λ _ x, if Nat.eqb x 6 then Some next_key else None;
  exact_string := λ _ x, Nat.eqb x 6;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false;
  xid_continue := λ _, false
|}.

Lemma next_valid w : names_valid next_strings w next_names.
Proof.
  constructor; last constructor. split; first done.
  unfold valid_text, codepoint. cbn. repeat constructor; done.
Qed.

(* Every object has a class. The forward function 3 owns its code 5,
   whose names tuple 9 contains str 6. The descriptor 4 can select
   the forward function or Echo 8. Both are reachable from its class. *)
Definition next_meta := ObjectRecord 0 (ClassBases []) ∅ [].
Definition next_class := put_attribute next_meta next_key 4.
Definition next_subject := put_attribute (ObjectRecord 1 Ordinary ∅ []) next_key 8.
Definition next_function := ObjectRecord 0 Ordinary ∅ [5].
Definition next_descriptor := ObjectRecord 0 Ordinary ∅ [3;8;6].
Definition next_code := ObjectRecord 0 Ordinary ∅ [9].
Definition next_tuple := ObjectRecord 0 (TupleItems (name_ids next_names)) ∅ [].
Definition next_object := ObjectRecord 0 Ordinary ∅ [].
Definition next_heap (_ : descent) : object_heap nat :=
  <[0 := Some next_meta]> (<[1 := Some next_class]> (<[2 := Some next_subject]>
  (<[3 := Some next_function]> (<[4 := Some next_descriptor]> (<[5 := Some next_code]>
  (<[9 := Some next_tuple]> (gset_to_gmap (Some next_object) ({[6;7;8]} : gset nat)))))))).

Lemma next_table w : code_table (next_heap w) 5 0 9 (name_ids next_names).
Proof. by exists next_code, next_tuple. Qed.

Definition next_attributes : attribute_model descent nat unit nat := {|
  graph := next_heap;
  ancestors := λ _ _, [];
  descriptor := λ _ d, if Nat.eqb d 4 then DescriptorSlots (Some tt) (Some tt)
                        else DescriptorSlots None None;
  plain_name := λ w _ name, payload next_strings w name;
  invoke_get := λ _ _ _ w out after, out = Returned (next_callable w) ∧ after = after_getter w;
  invoke_set := λ _ _ _ _ w out after, out = Raised 7 ∧ after = w;
  no_field := λ _ _ w e after, e = 7 ∧ after = w;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

(* The instance's stale value 8 is a callable, but the data descriptor
   has priority. The getter sees the spelling from the str payload. *)
Lemma next_priority w :
  field_at (next_heap w) 2 next_key = Some 8 ∧
  read_route_at next_attributes w 2 next_key = CallGetter 4 tt.
Proof.
  split.
  - change ((<[next_key:=8]> (∅ : gmap (list Z) nat)) !! next_key = Some 8).
    by rewrite lookup_insert_eq.
  - have Hfield : class_field (next_heap w) (λ _, []) 2 next_key = Some 4.
    { eapply class_field_here with (d := next_subject) (c := next_class); done. }
    change (select_read (descriptor next_attributes w)
      (class_field (next_heap w) (λ _, []) 2 next_key) (field_at (next_heap w) 2 next_key)
      = CallGetter 4 tt).
    rewrite Hfield. by eapply data_getter_first with (f := tt).
Qed.

Lemma next_get w :
  effect_at (generic_get next_attributes 2 6) w (Returned (next_callable w)) (after_getter w).
Proof.
  destruct (name_payload _ _ _ 0 6 next_key (next_valid w) eq_refl) as [_ Hname].
  have Hplain : plain_name next_attributes w 2 6 = Some next_key := Hname.
  intros out after. rewrite /generic_get Hplain (proj2 (next_priority w)). done.
Qed.

Definition next_dispatch (f : nat) (xs : list nat) (_ : descent) : destination unit callback :=
  match f, xs with
  | 3, [2] => PythonFrame tt
  | 8, [_] => NativeEntry Echo
  | _, _ => OtherEntry
  end.

Lemma next_dispatch_python f xs w key :
  next_dispatch f xs w = PythonFrame key -> f = 3 ∧ xs = [2] ∧ key = tt.
Proof.
  rewrite /next_dispatch. repeat case_match; try discriminate. by intros [= <-].
Qed.

Lemma next_dispatch_native f xs w key :
  next_dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /next_dispatch. repeat case_match; try discriminate. by eexists.
Qed.
