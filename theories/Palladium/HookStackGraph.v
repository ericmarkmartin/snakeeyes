From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Attributes AttributeHook Tracing CheckGraph CodeNames.
From SnakeEyes.Palladium Require Import RootOnly SavedGlobalModel GetterHeap.

(* A count of matched, cleared exceptions distinguishes one recovery
   from repeatedly catching the fallback's own exception. Either an
   ordinary descriptor call or a clear can replace __getattr__. *)
Definition hook_state := (access_state * nat)%type.
Definition saved_hook (w : hook_state) :=
  match w with (Installed _,0) => 27 | _ => 29 end.
Definition after_hook_getter (w : hook_state) := (Replaced,w.2).
Definition after_hook_clear (w : hook_state) := (w.1,S w.2).

Definition hook_record_at field fallback :=
  put_attribute (put_attribute (put_attribute global_meta getattribute_name 26)
    read_key field) getattr_name fallback.

(* Lookup service 3 dispatches to the class's generic getter 26.
   The original fallback 27 has code 28 holding Echo, the replacement
   29 has code 30 holding the generic getter and literal "target". *)
Definition hooked_base : object_heap nat :=
  <[26 := Some (global_plain [15;31])]> (<[27 := Some (global_plain [28])]>
  (<[28 := Some (global_plain [8])]> (<[29 := Some (global_plain [30])]>
  (<[30 := Some (global_plain [16;26])]> (<[31 := Some (global_plain [])]>
    access_base))))).
Definition hooked_at field fallback :=
  <[1 := Some (hook_record_at field fallback)]> hooked_base.
Definition hooked_heap (w : hook_state) := hooked_at (current_field w.1) (saved_hook w).

Lemma hooked_closed w : heap_closed (hooked_heap w).
Proof. apply check_closed_exact. destruct w as [[b|] [|n]]; vm_compute; reflexivity. Qed.

Lemma hooked_table w :
  code_table (hooked_heap w) 30 0 16 (name_ids target_names).
Proof. by exists (global_plain [16;26]),(global_names [12]). Qed.

Lemma hooked_lookup w :
  class_field (hooked_heap w) (λ _, []) 2 getattribute_name = Some 26 ∧
  class_field (hooked_heap w) (λ _, []) 2 getattr_name = Some (saved_hook w) ∧
  class_field (hooked_heap w) (λ _, []) 2 read_key = Some (current_field w.1).
Proof. by split; last split. Qed.

Lemma update_owner field fallback next saved :
  let previous := hook_record_at field fallback in
  let changed := put_attribute (put_attribute previous read_key next) getattr_name saved in
  <[1 := Some changed]> (hooked_at field fallback) = hooked_at next saved.
Proof.
  intros previous changed.
  rewrite /hooked_at insert_insert_eq /changed /previous /hook_record_at /put_attribute.
  cbn [attributes]. rewrite (insert_insert_ne _ read_key getattr_name); last done.
  by rewrite !insert_insert_eq.
Qed.

Lemma hook_sweep w rs :
  saved_hook w = 29 -> rooted (hooked_heap w) rs ->
  (live (sweep (hooked_heap w) rs) 27 <-> 27 ∈ rs).
Proof.
  intros H Hr. apply root_only; [apply hooked_closed|done|].
  unfold hooked_heap. rewrite H. apply check_no_incoming_ok.
  destruct w as [[b|] n]; vm_compute; reflexivity.
Qed.
