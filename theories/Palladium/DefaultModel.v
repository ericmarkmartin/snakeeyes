From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Text Metadata
  CodeNames VectorArguments Evaluation Attributes.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalGraph ParameterPlan
  ParameterCall KeywordDynamic KeywordGraph.

(* The getter alternates between the two immutable one-element
   tuples. A chosen phase can fail after making its edit. *)
Definition default_world := (bool * option bool)%type.
Definition next_default (w : default_world) : default_world := (negb w.1,w.2).
Definition current_tuple (w : default_world) := if w.1 then 16 else 15.
Definition current_default (w : default_world) := if w.1 then 12 else 13.
Definition getter_reply (w : default_world) : api_result nat nat :=
  if bool_decide (w.2 = Some w.1) then Raised 7
  else Returned (if w.1 then 5 else 2).

Definition defaults_key := Metadata.ascii "__defaults__".
Definition stored_function w := put_attribute (global_plain [4;11]) defaults_key (current_tuple w).
Definition default_heap w := <[3 := Some (stored_function w)]> (binding_heap PickInstalled).

Lemma default_closed w : heap_closed (default_heap w).
Proof.
  apply heap_put_attribute; [apply binding_closed|done|].
  destruct w as [[|] err]; [by exists (global_names [12])|by exists (global_names [13])].
Qed.

Lemma default_update w :
  <[3 := Some (put_attribute (stored_function w) defaults_key (current_tuple (next_default w)))]>
    (default_heap w) = default_heap (next_default w).
Proof. by rewrite /default_heap insert_insert_eq /stored_function /put_attribute /= insert_insert_eq. Qed.

Lemma default_tables w :
  code_table (default_heap w) 9 0 16 (name_ids target_names) ∧
  code_table (default_heap w) 4 0 15 (name_ids trigger_names).
Proof.
  split; [by exists (global_plain [16]), (global_names [12])|
    by exists (global_plain [15]), (global_names [13])].
Qed.

Lemma tuple_stored w :
  field_at (default_heap w) 3 defaults_key = Some (current_tuple w) ∧
  object_at (default_heap w) (current_tuple w) (global_names [current_default w]).
Proof.
  split; last by destruct w as [[|] err].
  by rewrite /field_at /default_heap lookup_insert_eq /stored_function /put_attribute /= lookup_insert_eq.
Qed.

Definition default_strings : text_model default_world nat nat := {|
  payload := λ _, payload binding_strings PickInstalled;
  exact_string := λ _, exact_string binding_strings PickInstalled;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false;
  xid_continue := λ _, false
|}.

Definition default_attribute : attribute_model default_world nat unit nat := {|
  graph := default_heap;
  ancestors := λ _ _, [];
  descriptor := λ _ d, descriptor switch_attributes PickInstalled d;
  plain_name := λ w _ name, payload default_strings w name;
  invoke_get := λ _ _ _ w out after, out = getter_reply w ∧ after = next_default w;
  invoke_set := λ _ _ _ _ w out after, out = Raised 7 ∧ after = w;
  no_field := λ _ _ w e after, e = 7 ∧ after = w;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Lemma change_defaults w :
  effect_at (generic_get default_attribute 2 13) w (getter_reply w) (next_default w).
Proof.
  have Hplain : plain_name default_attribute w 2 13 = Some trigger_key by done.
  have Hroute : read_route_at default_attribute w 2 trigger_key = CallGetter 14 tt.
  { have Hfield : class_field (default_heap w) (λ _, []) 2 trigger_key = Some 14.
    { eapply class_field_here with (d := global_receiver) (c := global_class); done. }
    change (select_read (descriptor default_attribute w)
      (class_field (default_heap w) (λ _, []) 2 trigger_key)
      (field_at (default_heap w) 2 trigger_key) = CallGetter 14 tt).
    rewrite Hfield. by eapply data_getter_first with (f := tt). }
  intros out after. by rewrite /generic_get Hplain Hroute.
Qed.

(* Project the current default values from the actual tuple in the
   graph. In particular, the caller's namespace is never consulted. *)
Definition default_layout := Parameters [target_key;trigger_key] 0.
Definition default_signature w f :=
  if bool_decide (f = 3) then
    match field_at (default_heap w) f defaults_key with
    | Some t =>
        match default_heap w !! t with
        | Some (Some d) =>
            match kind d with
            | TupleItems ds => Some (default_layout, ds)
            | _ => None
            end
        | _ => None
        end
    | None => None
    end
  else None.

Lemma default_signature_at w :
  default_signature w 3 = Some (default_layout,[current_default w]).
Proof.
  destruct (tuple_stored w) as [Hfield Htuple]. unfold object_at in Htuple.
  by rewrite /default_signature bool_decide_true // Hfield Htuple.
Qed.

Lemma tuple_defaults_live : defaults_live default_heap default_signature.
Proof.
  intros w f layout ds Hsig.
  destruct (decide (f = 3)) as [->|Hne]; last by rewrite /default_signature bool_decide_false in Hsig.
  rewrite default_signature_at in Hsig. injection Hsig as <- <-.
  constructor; last done. destruct w as [[|] err]; by exists (global_plain []).
Qed.

Definition default_values x := VectorArgs [] [(12,x)].
Definition default_packet w x :=
  Packet 3 default_layout (Params (default_values x) [current_default w] None None) [target_key].

Lemma default_selected w x :
  selected_packet default_strings default_signature w 3 (default_values x) =
    Some (default_packet w x).
Proof. by rewrite /selected_packet default_signature_at. Qed.

Lemma default_assignment w x :
  packet_plan (default_packet w x) = Some ([x; current_default w], []).
Proof. done. Qed.
