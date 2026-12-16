From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Text Metadata
  CodeNames Attributes GlobalLookup.

Local Open Scope string_scope.

(* A data descriptor overwrites the module's binding for target, even
   on its exceptional path. The two code objects refer to actual str
   identities through separate co_names tuples. *)
Inductive binding_state := PickInstalled | PickAndRaise | EchoInstalled.
Definition original_binding (abort : bool) := if abort then PickAndRaise else PickInstalled.
Definition selected_target w := match w with EchoInstalled => 8 | _ => 5 end.
Definition switch_answer w : api_result nat nat :=
  match w with PickAndRaise => Raised 7 | _ => Returned 2 end.
Definition target_key := Metadata.ascii "target".
Definition trigger_key := Metadata.ascii "trigger".
Definition target_names : code_names nat := [(12,target_key)].
Definition trigger_names : code_names nat := [(13,trigger_key)].
Definition binding_strings : text_model binding_state nat nat := {|
  payload := λ _ x, match x with 12 => Some target_key | 13 => Some trigger_key | _ => None end;
  exact_string := λ _ x, Nat.eqb x 12 || Nat.eqb x 13;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false;
  xid_continue := λ _, false
|}.

Lemma binding_names_valid w :
  names_valid binding_strings w target_names ∧ names_valid binding_strings w trigger_names.
Proof.
  split; constructor; last constructor; first split; try done;
    unfold valid_text, codepoint; cbn; repeat constructor; done.
Qed.

Definition global_plain := ObjectRecord 0 Ordinary ∅.
Definition global_meta := ObjectRecord 0 (ClassBases []) ∅ [].
Definition global_class := put_attribute global_meta trigger_key 14.
Definition global_receiver := ObjectRecord 1 Ordinary ∅ [].
Definition global_namespace w := put_attribute (global_plain []) target_key (selected_target w).
Definition global_names ids := ObjectRecord 0 (TupleItems ids) ∅ [].

(* Function 3 owns code 4, 5 owns 6 and 10 owns 9. The switch and
   outer functions share namespace 11. No object retains picker 5
   through this graph after the descriptor changes the binding. *)
Definition binding_base : object_heap nat :=
  <[0 := Some global_meta]> (<[1 := Some global_class]> (<[2 := Some global_receiver]>
  (<[3 := Some (global_plain [4;11])]> (<[4 := Some (global_plain [15])]>
  (<[5 := Some (global_plain [6])]> (<[9 := Some (global_plain [16])]>
  (<[10 := Some (global_plain [9;11])]> (<[14 := Some (global_plain [11;8;7])]>
  (<[15 := Some (global_names [13])]> (<[16 := Some (global_names [12])]>
    (gset_to_gmap (Some (global_plain [])) ({[6;7;8;12;13]} : gset nat)))))))))))).
Definition binding_heap w := <[11 := Some (global_namespace w)]> binding_base.

Lemma binding_tables w :
  code_table (binding_heap w) 9 0 16 (name_ids target_names) ∧
  code_table (binding_heap w) 4 0 15 (name_ids trigger_names).
Proof.
  split; [by exists (global_plain [16]), (global_names [12])|
    by exists (global_plain [15]), (global_names [13])].
Qed.

Lemma binding_change w :
  <[11 := Some (put_attribute (global_namespace w) target_key 8)]> (binding_heap w) =
    binding_heap EchoInstalled.
Proof.
  rewrite /binding_heap insert_insert_eq /global_namespace /put_attribute /= insert_insert_eq.
  done.
Qed.

Definition read_namespace name : effect binding_state (option nat) nat :=
  λ w, succeed (match payload binding_strings w name with
    | Some key => field_at (binding_heap w) 11 key
    | None => None
    end) w.
Definition read_target := resolve_name read_namespace (λ _, succeed None)
  (λ _ w err after, err = 7 ∧ after = w).

Lemma target_at w :
  effect_at (read_target 12) w (Returned (selected_target w)) w.
Proof.
  destruct (name_payload _ _ _ 0 12 target_key (proj1 (binding_names_valid w)) eq_refl)
    as [_ Hname].
  apply global_value. intros r after.
  rewrite /read_namespace Hname /field_at /binding_heap lookup_insert_eq.
  by rewrite /global_namespace /put_attribute /= lookup_insert_eq.
Qed.

Definition switch_attributes : attribute_model binding_state nat unit nat := {|
  graph := binding_heap;
  ancestors := λ _ _, [];
  descriptor := λ _ d, if Nat.eqb d 14 then DescriptorSlots (Some tt) (Some tt)
                        else DescriptorSlots None None;
  plain_name := λ w _ name, payload binding_strings w name;
  invoke_get := λ _ _ _ w out after, out = switch_answer w ∧ after = EchoInstalled;
  invoke_set := λ _ _ _ _ w out after, out = Raised 7 ∧ after = w;
  no_field := λ _ _ w e after, e = 7 ∧ after = w;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Lemma trigger_at w :
  effect_at (generic_get switch_attributes 2 13) w (switch_answer w) EchoInstalled.
Proof.
  destruct (name_payload _ _ _ 0 13 trigger_key (proj2 (binding_names_valid w)) eq_refl)
    as [_ Hname].
  have Hplain : plain_name switch_attributes w 2 13 = Some trigger_key := Hname.
  have Hroute : read_route_at switch_attributes w 2 trigger_key = CallGetter 14 tt.
  { have Hfield : class_field (binding_heap w) (λ _, []) 2 trigger_key = Some 14.
    { eapply class_field_here with (d := global_receiver) (c := global_class); done. }
    change (select_read (descriptor switch_attributes w)
      (class_field (binding_heap w) (λ _, []) 2 trigger_key)
      (field_at (binding_heap w) 2 trigger_key) = CallGetter 14 tt).
    rewrite Hfield. by eapply data_getter_first with (f := tt). }
  intros out after. by rewrite /generic_get Hplain Hroute.
Qed.
