From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Attributes Methods Tracing MethodLookup
  VectorArguments VectorCall VectorForward VectorCases.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing MethodGraph TracingUpdates
  GraphBootstrap GraphRead ItemCalls VectorArguments VectorForward.

Lemma vm_closed changed : heap_closed (vm_graph changed).
Proof.
  have Hmeta : is_class (vm_graph changed) 7 by exists vm_class, [].
  have Hdirect : is_class (vm_graph changed) 0 by exists vm_direct, [].
  have Hother : is_class (vm_graph changed) 3.
  { exists (if changed then vm_direct else vm_getter), []. by destruct changed. }
  have Hbase : record_valid (vm_graph changed) vm_class.
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  have Hfn : live (vm_graph changed) 4 by exists (vm_obj 7).
  have Hmethod : record_valid (vm_graph changed) vm_direct by apply put_attribute_valid.
  intros x d Hx.
  have Hrecord : d = vm_class ∨ d = vm_direct ∨
      d = (if changed then vm_direct else vm_getter) ∨ d = vm_obj 7 ∨
      d = vm_obj 0 ∨ d = vm_shadow 0 ∨ d = vm_obj 3 ∨ d = vm_shadow 3 ∨ d = vm_keys.
  { destruct changed; rewrite /object_at /vm_graph /vm_common !lookup_insert_Some
      lookup_gset_to_gmap_Some in Hx;
      repeat match type of Hx with
      | _ ∨ _ => destruct Hx as [Hx|Hx]
      | _ ∧ _ => destruct Hx as [_ Hx]
      end; try discriminate; injection Hx as <-; repeat first [by left|right|reflexivity]. }
  destruct Hrecord as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; try done.
  - destruct changed; first done. apply put_attribute_valid; last done. by exists (vm_obj 7).
  - by apply initial_record_valid.
  - by apply initial_record_valid.
  - apply put_attribute_valid; first done. by apply initial_record_valid.
  - by apply initial_record_valid.
  - apply put_attribute_valid; first done. by apply initial_record_valid.
  - apply initial_record_valid; first done. intros y. rewrite list_elem_of_singleton.
    intros ->. by exists (vm_obj 7).
Qed.

(* The selector reads only the graph. This witness may forget the
   scenario and event log even though call outcomes depend on them. *)
Definition vm_projection (h : object_heap nat) (p : nat * nat) :=
  let changed := match h !! 5 with Some None => true | _ => false end in
  Some (lookup_source vm_attrs vm_lookup p.1 p.2 (VectorWorld changed VectorSuccess [])).

Lemma vm_projection_exact x k w :
  vm_projection (heap_of vm w) (x,k) = Some (lookup_source vm_attrs vm_lookup x k w).
Proof. destruct w as [[] mode events]; done. Qed.

Definition vm_swapped := <[3 := Some (put_attribute vm_getter run_name 4)]> (vm_graph false).
Lemma vm_retirement : <[5 := None]> vm_swapped = vm_graph true.
Proof. done. Qed.

Definition vm_input := method_input 6 vm_args.
Definition vm_members := vector_members (Some 11) vm_input.

Section Proofs.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).
  Variable rest : vector_world -> option vector_error -> iProp Σ.

  Lemma read_vm_method γ :
    ⊢ item_choice_spec (vector_runtime γ (heap_of vm) rest) (root γ) (root γ)
      (lookup_source vm_attrs vm_lookup) (graph_read γ vm_projection).
  Proof. exact (graph_choice γ _ _ _ _ _ _ vm_projection_exact). Qed.

  Lemma vm_reentry γ names :
    ⊢ reentry_spec vm (vector_runtime γ (heap_of vm) rest) (root γ) names.
  Proof. exact (graph_reentry γ vm rest names (vm_stable names)). Qed.

  Lemma traced_getter γ rs :
    5 ∉ rs -> tracing_state γ (vm_graph false) rs ==∗
      tracing_state γ (vm_graph true) (rs ⊎ {[+ 4 +]}) ∗ root γ 4 ∗ retired γ 5.
  Proof.
    iIntros (H5) "Hs".
    iMod (traced_root _ _ _ 5 with "Hs") as "[Hs Hd]"; first by exists (vm_obj 7).
    iMod (traced_put_attribute _ _ _ 3 vm_getter run_name 4 with "Hs") as "Hs";
      [done|by exists (vm_obj 7)|].
    iMod (traced_root _ _ _ 4 with "Hs") as "[Hs Hf]"; first by exists (vm_obj 7).
    have Horder : rs ⊎ {[+ 5 +]} ⊎ {[+ 4 +]} = rs ⊎ {[+ 4 +]} ⊎ {[+ 5 +]} by multiset_solver.
    iEval (rewrite Horder) in "Hs".
    iMod (traced_last γ vm_swapped _ 5 (vm_obj 7) (eq_refl _) with "Hs Hd") as "[Hs Hr]".
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    { rewrite vm_retirement. apply vm_closed. }
    iEval (rewrite vm_retirement) in "Hs". by iFrame.
  Qed.

  (* The frame and all its aliases survive replacing and retiring the
     descriptor. The owned result outlives the whole vector loan. *)
  Lemma traced_vector γ rs :
    5 ∉ rs -> tracing_state γ (vm_graph false) rs ==∗
      tracing_state γ (vm_graph true) (rs ⊎ {[+ 12 +]}) ∗ root γ 12 ∗ retired γ 5 ∗
      ⌜run_vector 6 vm_args (before_vector VectorSuccess) (Returned 12)
        (first_vector VectorSuccess)⌝.
  Proof.
    iIntros (H5) "[Hs Hfacts]".
    have Hlive : live (heap_of vm (before_vector VectorSuccess)) 6 by exists (vm_obj 3).
    have Hvalid := proj1 (vm_ready _ _ Hlive).
    iMod (acquire_arguments γ _ _ _ _ _ Hvalid with "Hs") as "[Hs Ha]".
    iMod (traced_getter γ (rs ⊎ list_to_set_disj vm_members)
      with "[Hs Hfacts]") as "([Hs Hfacts] & Hf & Hr)".
    { rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
      have Hmembers : vm_members = [6;12;12;11;10] by done.
      rewrite Hmembers !elem_of_cons elem_of_nil. naive_solver. }
    { by iFrame. }
    iMod (retain_keyword_value γ _ _ (Some 11) vm_input 0 10 12 (eq_refl _)
      with "Hs Ha") as "(Hs & Ha & Hresult)".
    have Horder : rs ⊎ list_to_set_disj vm_members ⊎ {[+ 4 +]} ⊎ {[+ 12 +]} =
        rs ⊎ list_to_set_disj vm_members ⊎ {[+ 12 +]} ⊎ {[+ 4 +]} by multiset_solver.
    iEval (rewrite Horder) in "Hs".
    iMod (traced_drop γ (vm_graph true) _ 4 with "[Hs Hfacts] Hf") as "[Hs Hfacts]";
      first by iFrame.
    iMod (release_arguments with "Hs Ha") as "Hs".
    have Hrelease : (rs ⊎ list_to_set_disj vm_members ⊎ {[+ 12 +]}) ∖
        list_to_set_disj vm_members = rs ⊎ {[+ 12 +]}.
    { apply gmultiset_eq. intros x. rewrite multiplicity_difference !multiplicity_disj_union. lia. }
    iEval (rewrite Hrelease) in "Hs". iFrame. iPureIntro. by apply (first_callback VectorSuccess).
  Qed.

  Example retired_getter_result :
    ⊢ |==> ∃ γ, tracing_state γ (vm_graph true) {[+ 12 +]} ∗
      root γ 12 ∗ retired γ 5 ∗
      ⌜run_vector 6 vm_args (before_vector VectorSuccess) (Returned 12)
        (first_vector VectorSuccess)⌝.
  Proof.
    iMod (bootstrap_graph _ ∅ (vm_closed false)) as (γ) "(Hs & _ & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (traced_vector with "Hs") as "(Hs & Hr & Hd & %Hstep)".
    { intros Hbad. by rewrite gmultiset_elem_of_empty in Hbad. }
    iEval (rewrite left_id_L) in "Hs". iExists γ. by iFrame.
  Qed.
End Proofs.
