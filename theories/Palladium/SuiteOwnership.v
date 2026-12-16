From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Collection Tracing ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Reference ContextManager
  Collection Tracing ExceptionStack Size.
From SnakeEyes.Palladium Require Import Language Execution Binding ExpressionTransition
  ManagerAssets HandlerAssets PublicBinding StatementSlots WithTailRuns WithTailWP.

(* Keep one occurrence for the exit itself. A return transfers its
   reference to the caller, whereas an exception keeps it pending.
   Handled objects remain independent of either of those references. *)
Definition retained_slots {Id} (fixed protected : list Id) (out : local_result Id Id Id) :=
  exit_identity out.2 :: fixed ++ out.1 ++ protected.

Section Components.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable protected : list Id.
  Local Notation resource := (W -> option Id -> iProp Σ).

  (* A logical binding can expose the graph while retaining its own
     representation. Some bindings own only part of the graph. This
     stronger rule requires access to each record, as for a sweep. *)
  Definition exposes_store (runtime side : resource) :=
    ∀ w e, runtime w e ⊣⊢
      graph_state γ id (heap w) e ∗ group_facts γ (records (heap w)) ∗
      list_roots γ protected ∗ side w e.

End Components.

Section Public.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable protected : list Id.

  Lemma public_store {V} (view : V -> W) valid runtime side :
    exposes_store γ (λ v,heap (view v)) protected runtime side ->
    exposes_store γ heap protected (public_state view valid runtime) (public_state view valid side).
  Proof.
    intros Hparts w e. iSplit.
    - iDestruct 1 as (v [<- Hv]) "H". iEval (rewrite Hparts) in "H".
      iDestruct "H" as "($ & $ & $ & H)". iExists v. by iFrame.
    - iIntros "(Hg & Hfacts & Hrefs & H)". iDestruct "H" as (v [<- Hv]) "H".
      iExists v. iSplit; first done. rewrite Hparts. by iFrame.
  Qed.
End Public.

Section Managed.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable s : handler_stack Id.

  Definition after_scope (reserve : W -> iProp Σ) w e :=
    (machine_token (Id:=Id) δ (w,e) ∗ handler_control η s ∗ reserve w)%I.

  Lemma managed_store reserve :
    (∀ w, extra w ⊣⊢ group_facts γ (records (heap w)) ∗ reserve w) ->
    exposes_store γ heap (handled_ids s) (managed_runtime γ η δ heap extra s) (after_scope reserve).
  Proof.
    intros Hextra w e.
    rewrite /managed_runtime /physical /graph_runtime /scope_assets /after_scope
      Hextra (scope_refs γ s).
    iSplit.
    - by iIntros "[[Ht [Hg [Hfacts Hreserve]]] [Hcontrol Hrefs]]"; iFrame.
    - by iIntros "(Hg & Hfacts & Hrefs & Ht & Hcontrol & Hreserve)"; iFrame.
  Qed.
End Managed.

Section Post.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable fixed protected : list Id.
  Variable runtime side : W -> option Id -> iProp Σ.
  Variable action : local_effect W Id Id Id.
  Variable xs : list Id.
  Variable w : W.
  Local Notation slots := (retained_slots fixed protected).

  Definition suite_owned out :=
    (∃ t roots, ⌜action xs w out t⌝ ∗ ⌜list_to_set_disj (slots out) ⊆ roots⌝ ∗
      tracing_state γ (heap t) roots ∗ list_roots γ (slots out) ∗ side t (local_pending out))%I.

  Lemma exit_transfer r :
    transfer (root γ) r ∗ indicator_root γ id (pending r) ⊣⊢ root γ (exit_identity r).
  Proof. destruct r; by rewrite /= ?left_id ?right_id. Qed.

  (* The whole runtime is recoverable, including the machine token
     and any private resources. Inclusion leaves room for other roots. *)
  Theorem statement_retained :
    exposes_store γ heap protected runtime side -> ∀ out,
    statement_post runtime (root γ) (list_roots γ fixed) action xs w out ⊣⊢ suite_owned out.
  Proof.
    intros Hparts out. iSplit.
    - iDestruct 1 as (t Hstep) "(Hfixed & Hxs & Hr & Hw)".
      iEval (rewrite Hparts) in "Hw".
      iDestruct "Hw" as "(Hg & Hfacts & Hhandled & Hrest)".
      iDestruct "Hg" as (roots) "[Hs He]".
      iAssert (list_roots γ (slots out)) with "[Hfixed Hxs Hr He Hhandled]" as "Href".
      { rewrite /retained_slots list_roots_cons !list_roots_app -(exit_transfer out.2).
        by iFrame. }
      iDestruct (list_roots_included with "Hs Href") as %Hroots.
      iExists t,roots. rewrite /tracing_state. by iFrame.
    - iDestruct 1 as (t roots Hstep _) "([Hs Hfacts] & Hrefs & Hrest)".
      iEval (rewrite /retained_slots list_roots_cons !list_roots_app
        -(exit_transfer out.2)) in "Hrefs".
      iDestruct "Hrefs" as "([Hr He] & Hfixed & Hxs & Hhandled)".
      iExists t. rewrite Hparts. by iFrame.
  Qed.
End Post.

Section Coverage.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (fixed rest : gmultiset Id) (x : Id).

  Lemma retained_extras fixed rest :
    fixed ⊆ rest -> rest = fixed ⊎ (rest ∖ fixed).
  Proof.
    intros Hsub. apply gmultiset_eq. intros x.
    rewrite multiplicity_disj_union multiplicity_difference.
    specialize (Hsub x). lia.
  Qed.

  (* Any ownership outside the visible statement must be counted too.
     It can preserve objects transitively, through other heap records. *)
  Lemma reaches_partition h fixed rest x :
    reaches h (fixed ⊎ rest) x <-> reaches h fixed x ∨ reaches h rest x.
  Proof.
    split.
    - intros Hreach. induction Hreach as [x Hx|x d y Hx IH Hd Hy].
      + apply gmultiset_elem_of_disj_union in Hx as [Hx|Hx].
        * left. by constructor.
        * right. by constructor.
      + destruct IH as [IH|IH].
        * left. eapply ReachEdge; eassumption.
        * right. eapply ReachEdge; eassumption.
    - intros [Hreach|Hreach].
      + eapply reaches_more_roots; last exact Hreach. intros y Hy.
        rewrite gmultiset_elem_of_disj_union. by left.
      + eapply reaches_more_roots; last exact Hreach. intros y Hy.
        rewrite gmultiset_elem_of_disj_union. by right.
  Qed.

  Lemma marked_partition h fixed rest x :
    heap_closed h -> rooted h (fixed ⊎ rest) ->
    (x ∈ mark h (fixed ⊎ rest) <-> x ∈ mark h fixed ∨ x ∈ mark h rest).
  Proof.
    intros Hc Hr.
    have Hf : rooted h fixed.
    { intros y Hy. apply Hr. rewrite gmultiset_elem_of_disj_union. by left. }
    have Hs : rooted h rest.
    { intros y Hy. apply Hr. rewrite gmultiset_elem_of_disj_union. by right. }
    by rewrite (mark_exact _ _ Hc Hr) (mark_exact _ _ Hc Hf)
      (mark_exact _ _ Hc Hs) reaches_partition.
  Qed.
End Coverage.
