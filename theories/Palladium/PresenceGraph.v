From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Constants CodeNames Text Attributes
  BuiltinHasattr.
From SnakeEyes.Palladium Require Import SavedGlobalModel GetterHeap.

Local Open Scope nat_scope.

(* A data descriptor returns itself after replacing its class entry.
   Dropping that value can run a finalizer that writes the receiver's
   instance field. No strong reference to the descriptor is stored in
   the observation log. *)
Module Watched.
  Inductive phase := Attached | Detached | Released.
  Record world := Snapshot { stage : phase; visited : list nat }.
  Definition initial := Snapshot Attached [].
  Definition advance (p : phase) (w : world) := Snapshot p (visited w).
  Definition observe x w := Snapshot (stage w) (x :: visited w).

  Definition identity c :=
    match c with
    | CTrue => 26 | CFalse => 27 | CNone => 28 | CEllipsis => 29
    | CNotImplemented => 30 | CZero => 31 | COne => 32 | CEmptyStr => 33
    | CEmptyBytes => 34 | CEmptyTuple => 35
    end.
  Definition constants : constant_model world nat nat :=
    {| constant_object := identity;
       distinct_constants := ltac:(intros a b; destruct a,b; cbn; congruence);
       invalid_constant := λ _ _ _ _ _, False |}.

  Definition strings : text_model world nat nat := {|
    payload := λ _, payload access_strings Replaced;
    exact_string := λ _, exact_string access_strings Replaced;
    utf8_cache := λ _ _, None;
    utf8_cache_plain := ltac:(intros; discriminate);
    make_text := λ _ _ _ _, False;
    fail_text := λ _ _ _ _, False;
    xid_start := λ _, false;
    xid_continue := λ _, false
  |}.

  Definition starting : object_heap nat :=
    gset_to_gmap (Some (global_plain [])) ({[26;27;28;29;30;31;32;33;34;35]} : gset nat)
      ∪ access_heap (Installed false).
  Definition detached :=
    <[1 := Some (put_attribute (owner_record (Installed false)) read_key 11)]> starting.
  Definition changed := <[2 := Some (put_attribute shadow_record read_key 11)]> detached.
  Definition released := <[14 := None]> changed.

  Definition heap w :=
    match stage w with Attached => starting | Detached => detached | Released => released end.
  Definition field p := match p with Released => 11 | _ => 13 end.
  Definition globals := [24;26;27;28;29;30;31;32;33;34;35].
  Definition reserve : gmultiset nat := list_to_set_disj globals.

  Lemma closed w : heap_closed (heap w).
  Proof. apply check_closed_exact. destruct w as [[] log]; vm_compute; reflexivity. Qed.

  Lemma table w :
    code_table (heap w) 25 0 17 (name_ids read_names) ∧ names_valid strings w read_names.
  Proof.
    split.
    - destruct w as [[] log]; by exists (global_plain [17;3]), (global_names [6]).
    - exact (proj1 (access_names Replaced)).
  Qed.

  Lemma booleans w b : live (heap w) (BuiltinPresence.boolean constants b).
  Proof. destruct w as [[] log],b; by exists (global_plain []). Qed.

  Lemma field_value w : field_at (heap w) 2 read_key = Some (field (stage w)).
  Proof. by destruct w as [[] log]. Qed.

  Lemma descriptor_live w : live (heap w) 14 <-> stage w ≠ Released.
  Proof.
    destruct w as [[] log]; try (split; [done|intros; by exists active_descriptor]).
    split; last done. intros (d & H). unfold object_at in H. discriminate.
  Qed.
End Watched.
