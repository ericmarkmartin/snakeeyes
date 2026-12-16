From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Collection Text Metadata
  CodeNames Attributes.
From SnakeEyes.Palladium Require Import SavedGlobalModel.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Inductive access_state := Installed (abort : bool) | Replaced.
Definition current_field w := match w with Installed _ => 14 | Replaced => 11 end.
Definition read_key := Metadata.ascii "field".
Definition get_key := Metadata.ascii "__get__".
Definition set_key := Metadata.ascii "__set__".
Definition read_names : code_names nat := [(6,read_key)].
Definition access_strings : text_model access_state nat nat := {|
  payload := λ _ x, match x with 6 => Some read_key | 12 => Some target_key | _ => None end;
  exact_string := λ _ x, Nat.eqb x 6 || Nat.eqb x 12;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false;
  xid_continue := λ _, false
|}.

Lemma access_names w :
  names_valid access_strings w read_names ∧ names_valid access_strings w target_names.
Proof.
  split; constructor; last constructor; first split; try done;
    unfold valid_text, codepoint; cbn; repeat constructor; done.
Qed.

Definition owner_record w := put_attribute global_meta read_key (current_field w).
Definition shadow_record := put_attribute global_receiver read_key 13.
Definition active_descriptor := ObjectRecord 18 Ordinary ∅ [].
Definition descriptor_type :=
  put_attribute (put_attribute global_meta get_key 4) set_key 19.
Definition fallback_mapping := put_attribute (global_plain [1;11;7]) target_key 8.

(* Function 10 owns code 9 which holds the lookup service 3. Descriptor
   14 has type 18 with a getter 4 and setter marker 19. Getter 4 owns
   code 5, globals 21 and builtins mapping 20. No code object, closure
   or namespace holds the original descriptor after the class edit. *)
Definition reader_aux : object_heap nat :=
  <[22 := Some (global_plain [23])]> (<[23 := Some (global_plain [17;3])]>
  (<[24 := Some (global_plain [25])]> (<[25 := Some (global_plain [17;3])]>
    (gset_to_gmap (Some (global_plain [])) ({[6;7;8;11;12;13;15;19;21]} : gset nat))))).

Definition access_base : object_heap nat :=
  <[0 := Some global_meta]> (<[2 := Some shadow_record]>
  (<[3 := Some (global_plain [7;15])]> (<[4 := Some (global_plain [5;21;20])]>
  (<[5 := Some (global_plain [16])]> (<[9 := Some (global_plain [17;3])]>
  (<[10 := Some (global_plain [9])]> (<[14 := Some active_descriptor]>
  (<[16 := Some (global_names [12])]> (<[17 := Some (global_names [6])]>
  (<[18 := Some descriptor_type]> (<[20 := Some fallback_mapping]>
    reader_aux))))))))))).
Definition access_heap w := <[1 := Some (owner_record w)]> access_base.

Lemma access_tables w :
  code_table (access_heap w) 9 0 17 (name_ids read_names) ∧
  code_table (access_heap w) 5 0 16 (name_ids target_names).
Proof.
  split; [by exists (global_plain [17;3]), (global_names [6])|
    by exists (global_plain [16]), (global_names [12])].
Qed.

Lemma other_readers w code :
  code = 23 ∨ code = 25 ->
  code_table (access_heap w) code 0 17 (name_ids read_names).
Proof.
  intros [-> | ->]; by exists (global_plain [17;3]), (global_names [6]).
Qed.

Lemma access_closed w : heap_closed (access_heap w).
Proof. apply check_closed_exact. destruct w; vm_compute; reflexivity. Qed.

Lemma access_update w :
  <[1 := Some (put_attribute (owner_record w) read_key 11)]> (access_heap w) =
    access_heap Replaced.
Proof.
  by rewrite /access_heap insert_insert_eq /owner_record /put_attribute;
    cbn [attributes]; rewrite insert_insert_eq.
Qed.

Lemma descriptor_unlinked x d : object_at (access_heap Replaced) x d -> ¬strong_edge d 14.
Proof.
  rewrite -children_exact. intros Hx.
  rewrite /object_at /access_heap /access_base /reader_aux in Hx.
  repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]]).
  all: try (apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]).
  all: rewrite -bool_decide_eq_false; reflexivity.
Qed.

Theorem descriptor_sweep roots :
  rooted (access_heap Replaced) roots ->
  (live (sweep (access_heap Replaced) roots) 14 <-> 14 ∈ roots).
Proof.
  intros Hr. rewrite sweep_live //; last apply access_closed.
  split; last by constructor. intros H. inversion H; subst; first done.
  exfalso. by eapply descriptor_unlinked.
Qed.
