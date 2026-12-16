From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing.
From SnakeEyes.Palladium Require Import SavedGlobalModel.

Section Graph.
  Variable w : binding_state.
  Local Notation h := (binding_heap w).

  Lemma binding_live_target : live h (selected_target w).
  Proof.
    destruct w; [by exists (global_plain [6])|by exists (global_plain [6])|
      by exists (global_plain [])].
  Qed.

  Lemma binding_extra_valid refs :
    Forall (live h) refs -> record_valid h (global_plain refs).
  Proof.
    have Hmeta : is_class h 0 by exists global_meta, [].
    intros Hlive. split.
    - intros x [[<-|[]]|[(key & Hkey)|[Hx|[]]]].
      + by apply live_class.
      + simpl in Hkey. by rewrite lookup_empty in Hkey.
      + by eapply Forall_forall.
    - by intros x [<-|[]].
  Qed.

  Lemma binding_closed : heap_closed h.
  Proof.
    have Hmeta : is_class h 0 by exists global_meta, [].
    have Hclass : is_class h 1 by exists global_class, [].
    have Hplain : record_valid h (global_plain []) by apply initial_record_valid.
    intros x d Hx. rewrite /object_at /binding_heap /binding_base in Hx.
    repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]]).
    - apply put_attribute_valid; [apply binding_live_target|done].
    - apply initial_record_valid; first done. intros y. by rewrite elem_of_nil.
    - apply put_attribute_valid; first by exists (global_plain [11;8;7]).
      apply initial_record_valid; first done. intros y. by rewrite elem_of_nil.
    - by apply initial_record_valid.
    - apply binding_extra_valid. constructor; first by exists (global_plain [15]).
      constructor; [by exists (global_namespace w)|done].
    - apply binding_extra_valid. constructor; [by exists (global_names [13])|done].
    - apply binding_extra_valid. constructor; [by exists (global_plain [])|done].
    - apply binding_extra_valid. constructor; [by exists (global_names [12])|done].
    - apply binding_extra_valid. constructor; first by exists (global_plain [16]).
      constructor; [by exists (global_namespace w)|done].
    - apply binding_extra_valid. constructor; first by exists (global_namespace w).
      constructor; first by exists (global_plain []). constructor; [by exists (global_plain [])|done].
    - apply initial_record_valid; first done. intros y Hy.
      change (y ∈ [13]) in Hy. apply list_elem_of_singleton in Hy as ->. by exists (global_plain []).
    - apply initial_record_valid; first done. intros y Hy.
      change (y ∈ [12]) in Hy. apply list_elem_of_singleton in Hy as ->. by exists (global_plain []).
    - apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]. done.
  Qed.
End Graph.

Local Notation changed := (binding_heap EchoInstalled).

(* After rebinding there is no graph path from any other object to
   the original target. Reachability now depends exactly on a root. *)
Lemma picker_unlinked x d : object_at changed x d -> ¬strong_edge d 5.
Proof.
  rewrite -children_exact. intros Hx.
  rewrite /object_at /binding_heap /binding_base in Hx.
  repeat (rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]]).
  all: try (apply lookup_gset_to_gmap_Some in Hx as [_ [= <-]]).
  all: rewrite -bool_decide_eq_false; reflexivity.
Qed.

Lemma picker_sweep rs :
  rooted changed rs -> (live (sweep changed rs) 5 <-> 5 ∈ rs).
Proof.
  intros Hr. rewrite sweep_live //; last apply binding_closed.
  split; last by constructor.
  intros Hreach. inversion Hreach; subst; first done.
  exfalso. by eapply picker_unlinked.
Qed.
