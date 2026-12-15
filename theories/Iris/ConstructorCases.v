From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing Methods CallFrame ConstructorCases.
From SnakeEyes.Iris Require Import Ownership Allocation Tracing GraphBootstrap MethodGraph
  TracingUpdates ScopedAllocation.

Lemma single_edge_valid `{Countable Id} (h : object_heap Id) cls x :
  is_class h cls -> live h x ->
  record_valid h (ObjectRecord cls Objects.Ordinary ∅ [x]).
Proof.
  intros Hc Hx. split.
  - intros y [[<-|[]]|[(key & Hfield)|[Hy|[]]]].
    + by apply live_class.
    + rewrite /= lookup_empty in Hfield. discriminate.
    + by rewrite list_elem_of_singleton in Hy; subst y.
  - by intros y [<-|[]].
Qed.

Lemma ctor_closed : heap_closed ctor_initial.
Proof.
  have Hmeta : is_class ctor_initial 0 by exists ctor_meta, [].
  have Hbase : is_class ctor_initial 1 by exists ctor_base, [].
  have Hclass : is_class ctor_initial 12 by exists ctor_meta, [].
  have Hroot : record_valid ctor_initial ctor_meta.
  { apply initial_record_valid; first done. intros y. by rewrite elem_of_nil. }
  intros x d Hx.
  have Hrecord : d = ctor_meta ∨ d = ctor_base ∨ d = ctor_child ∨
      d = ctor_dict ∨ d = ctor_tuple ∨ d = ctor_leaf.
  { rewrite /object_at /ctor_initial !lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
    repeat match type of Hx with
    | _ ∨ _ => destruct Hx as [Hx|Hx]
    | _ ∧ _ => destruct Hx as [_ Hx]
    end; injection Hx as <-; repeat first [by left | right | reflexivity]. }
  destruct Hrecord as [->|[->|[->|[->|[->| ->]]]]]; first done.
  - apply put_attribute_valid; first by exists ctor_leaf.
    apply put_attribute_valid; first by exists ctor_leaf. done.
  - apply put_attribute_valid; first by exists ctor_leaf.
    apply initial_record_valid; first done. intros y. by rewrite list_elem_of_singleton; intros ->.
  - apply single_edge_valid; first done. by exists ctor_leaf.
  - apply initial_record_valid; first done. intros y. rewrite list_elem_of_singleton.
    intros ->. by exists ctor_leaf.
  - by apply initial_record_valid.
Qed.

Lemma ctor_changed_closed : heap_closed ctor_changed.
Proof. apply heap_put_attribute; [exact ctor_closed|done|by exists ctor_leaf]. Qed.

Lemma ctor_instance_valid : record_valid ctor_ready ctor_instance.
Proof.
  apply initial_record_valid; last done. by exists (put_attribute ctor_child init_name 5), [1].
Qed.

Lemma ctor_invalid_valid : record_valid ctor_bad ctor_invalid.
Proof. apply single_edge_valid; [by exists ctor_meta, []|by exists ctor_instance]. Qed.

(* At this point the initializer's invalid answer still retains the
   instance. It is impossible to retire the instance first. *)
Lemma ctor_retained : ¬no_incoming ctor_bad 11.
Proof.
  intros H. apply (H 13 ctor_invalid); [done|done|].
  right; right; left. by apply list_elem_of_singleton.
Qed.

Definition ctor_roots : gmultiset nat :=
  {[+ 1 +]} ⊎ {[+ 9 +]} ⊎ {[+ 8 +]} ⊎ {[+ 5 +]}.

Lemma ctor_rooted : rooted ctor_initial ctor_roots.
Proof.
  intros x. rewrite /ctor_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[->| ->]| ->]| ->]; [by exists ctor_base|by exists ctor_tuple|
    by exists ctor_dict|by exists ctor_leaf].
Qed.

Section Tracing.
  Context `{!objectsG Σ nat}.
  Implicit Types (γ : object_names) (rs : gmultiset nat).

  Lemma trace_creator γ rs :
    tracing_state γ ctor_initial rs ==∗
      tracing_state γ ctor_ready (rs ⊎ {[+ 11 +]}) ∗ root γ 11.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ ctor_creator with "Hs") as "[Hs Ht]".
    { split; [by exists ctor_leaf|by exists ctor_base]. }
    iMod (traced_put_attribute _ _ _ 2 ctor_child init_name 5 with "Hs") as "Hs";
      [done|by exists ctor_leaf|].
    iMod (traced_allocate γ ctor_changed _ 11 ctor_instance (eq_refl _) ctor_instance_valid with "Hs")
      as "Hs".
    iApply (traced_return _ _ _ _ 11 with "Hs Ht"). by exists ctor_instance.
  Qed.

  Lemma trace_ctor_success γ rs a :
    tracing_state γ ctor_initial rs ==∗
      tracing_state γ ctor_ready (rs ⊎ {[+ 11 +]}) ∗ root γ 11 ∗
      ⌜ctor_apply 1 a (begin_call ReadyResult) (Returned 11) (ctor_success a)⌝.
  Proof.
    iIntros "Hs". iMod (trace_creator with "Hs") as "[Hs Ho]".
    iMod (traced_capture _ _ _ ctor_initializer with "Hs") as "[Hs Ht]".
    { split; [by exists ctor_leaf|by exists ctor_instance]. }
    iMod (traced_return _ _ _ _ 7 with "Hs Ht") as "[Hs Hnone]"; first by exists ctor_leaf.
    iMod (traced_drop with "Hs Hnone") as "Hs". iFrame. iPureIntro. by apply ctor_subclass.
  Qed.

  Lemma trace_ctor_alias γ rs a b :
    tracing_state γ ctor_ready (rs ⊎ {[+ 11 +]}) -∗ root γ 11 ==∗
      tracing_state γ ctor_ready (rs ⊎ {[+ 11 +]} ⊎ {[+ 11 +]}) ∗
      root γ 11 ∗ root γ 11 ∗
      ⌜ctor_apply 11 b (ctor_success a) (Returned 11) (ctor_self a b)⌝.
  Proof.
    iIntros "Hs Ho".
    iMod (traced_capture _ _ _ ctor_callable with "Hs") as "[Hs Ht]".
    { split; [by exists ctor_leaf|by exists ctor_instance]. }
    iMod (traced_return _ _ _ _ 11 with "Hs Ht") as "[Hs Hresult]"; first by exists ctor_instance.
    iFrame. iPureIntro. by apply ctor_inherited_call.
  Qed.

  Lemma trace_ctor_foreign γ rs a :
    tracing_state γ ctor_initial rs ==∗
      tracing_state γ ctor_initial (rs ⊎ {[+ 10 +]}) ∗ root γ 10 ∗
      ⌜ctor_apply 1 a (begin_call ForeignResult) (Returned 10) (created ForeignResult a)⌝.
  Proof.
    iIntros "Hs".
    iMod (traced_capture _ _ _ ctor_creator with "Hs") as "[Hs Ht]".
    { split; [by exists ctor_leaf|by exists ctor_base]. }
    iMod (traced_return _ _ _ _ 10 with "Hs Ht") as "[Hs Hresult]"; first by exists ctor_leaf.
    iFrame. iPureIntro. by apply ctor_foreign.
  Qed.

  (* 15 is the exception object for InvalidReturn in this example.
     Install its root while the result and instance are both live. *)
  Lemma trace_ctor_reject γ rs a :
    11 ∉ rs -> 13 ∉ rs ->
    tracing_state γ ctor_initial rs ==∗
      tracing_state γ (constructor_heap (ctor_abandoned a)) (rs ⊎ {[+ 15 +]}) ∗
      root γ 15 ∗ retired γ 13 ∗ retired γ 11 ∗
      ⌜ctor_apply 1 a (begin_call BadResult) (Raised InvalidReturn) (ctor_abandoned a)⌝.
  Proof.
    iIntros (H11 H13) "Hs". iMod (trace_creator with "Hs") as "[Hs Ho]".
    iMod (traced_capture _ _ _ ctor_initializer with "Hs") as "[Hs Ht]".
    { split; [by exists ctor_leaf|by exists ctor_instance]. }
    iMod (traced_allocate γ ctor_ready _ 13 ctor_invalid (eq_refl _) ctor_invalid_valid
      with "Hs") as "Hs".
    iMod (traced_return _ _ _ _ 13 with "Hs Ht") as "[Hs Hv]"; first by exists ctor_invalid.
    iMod (traced_root _ _ _ 15 with "Hs") as "[Hs He]"; first by exists ctor_leaf.
    have Horder : rs ⊎ {[+ 11 +]} ⊎ {[+ 13 +]} ⊎ {[+ 15 +]} =
        rs ⊎ {[+ 15 +]} ⊎ {[+ 11 +]} ⊎ {[+ 13 +]}.
    { apply gmultiset_eq. intros x. rewrite !multiplicity_disj_union. lia. }
    iEval (rewrite Horder) in "Hs".
    iMod (discard_nested γ ctor_changed _ 11 ctor_instance 13 ctor_invalid
      ctor_changed_closed (eq_refl _) (eq_refl _) ltac:(discriminate) ctor_instance_valid
      with "Hs Hv Ho") as "(Hs & Hr & Hd)".
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    iFrame "He Hr Hd". iSplitL "Hs"; first by iExact "Hs".
    iPureIntro. by apply ctor_reject.
  Qed.

  Example construct_then_call :
    ⊢ |==> ∃ γ, tracing_state γ ctor_ready (ctor_roots ⊎ {[+ 11 +]} ⊎ {[+ 11 +]}) ∗
      ([∗ mset] x ∈ ctor_roots, root γ x) ∗ root γ 11 ∗ root γ 11 ∗
      ⌜ctor_apply 1 ctor_args (begin_call ReadyResult) (Returned 11) (ctor_success ctor_args) ∧
        ctor_apply 11 ctor_empty (ctor_success ctor_args) (Returned 11) (ctor_self ctor_args ctor_empty)⌝.
  Proof.
    iMod (bootstrap_graph _ _ ctor_closed ctor_rooted) as (γ) "(Hs & _ & Hroots)".
    iMod (trace_ctor_success _ _ ctor_args with "Hs") as "(Hs & Ho & %Hinit)".
    iMod (trace_ctor_alias _ _ ctor_args ctor_empty with "Hs Ho") as "(Hs & Ho & Hv & %Hcall)".
    iExists γ. by iFrame.
  Qed.

  Example abandon_constructor :
    ⊢ |==> ∃ γ, tracing_state γ (constructor_heap (ctor_abandoned ctor_args))
      (ctor_roots ⊎ {[+ 15 +]}) ∗ ([∗ mset] x ∈ ctor_roots, root γ x) ∗
      root γ 15 ∗ retired γ 13 ∗ retired γ 11 ∗
      ⌜ctor_apply 1 ctor_args (begin_call BadResult) (Raised InvalidReturn) (ctor_abandoned ctor_args)⌝.
  Proof.
    iMod (bootstrap_graph _ _ ctor_closed ctor_rooted) as (γ) "(Hs & _ & Hroots)".
    iMod (trace_ctor_reject _ _ ctor_args with "Hs") as "(Hs & He & Hr & Hd & %Herror)".
    { rewrite /ctor_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver. }
    { rewrite /ctor_roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver. }
    iExists γ. by iFrame.
  Qed.
End Tracing.
