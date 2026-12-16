From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Exception Errors ExceptionFields.
From SnakeEyes.Iris Require Import Ownership Collection Reference Tracing.
From SnakeEyes.Palladium Require Import CatchHeap CatchHeapWP CatchProgram CatchReport.

Local Open Scope nat_scope.

(* A write profile for the same stored context. The only operation
   requested is clearing with a null value. Releasing the old edge
   has no immediate finalizer in this graph profile. *)
Definition clear_context (w : link_world) (e : nat) :=
  if Nat.eqb e 16 then (false,w.2) else if Nat.eqb e 17 then (w.1,false) else w.
Definition clearing_fields : field_model link_world nat nat := {|
  view := view catch_fields;
  args := args catch_fields;
  linked := linked catch_fields;
  suppressed := suppressed catch_fields;
  type_name := type_name catch_fields;
  is_trace := is_trace catch_fields;
  install := λ f e v w u, f = Link ContextLink ∧ v = None ∧ u = clear_context w e;
  release_field := λ _ _ w u, u = w;
  bad_trace := bad_trace catch_fields
|}.

Lemma context_instance w x e :
  instance_of (view clearing_fields) w x = Some e ->
  x = e ∧ (e = 13 ∨ e = 16 ∨ e = 17).
Proof.
  change ((if is_error x then Some x else None) = Some e -> x = e ∧ (e = 13 ∨ e = 16 ∨ e = 17)).
  unfold is_error. case_bool_decide; last discriminate. by intros [= <-].
Qed.

Lemma context_erased w e :
  instance_of (view clearing_fields) w e = Some e -> context_of (clear_context w e) e = None.
Proof.
  intros H. destruct (context_instance _ _ _ H) as [_ [->|[->| ->]]]; by destruct w as [[] []].
Qed.

Lemma clear_field_exact w e err after :
  instance_of (view clearing_fields) w e = Some e ->
  replace clearing_fields (Link ContextLink) e None w err after <->
    after = clear_context w e.
Proof.
  intros He. split.
  - intros (mid & [[_ [_ ->]] _] & Hrelease).
    unfold clear_effect in Hrelease. by destruct (stored clearing_fields (Link ContextLink) w e).
  - intros ->. exists (clear_context w e). split.
    + split; first done. split; first by apply context_erased.
      split; last done. intros [| |[]] Hne; done.
    + unfold clear_effect. by destruct (stored clearing_fields (Link ContextLink) w e).
Qed.

(* An edit owns every object fact and preserves the whole multiset
   of roots. The new heap must be closed before the edit can commit. *)
Lemma traced_record_edit `{Countable Id, !objectsG Σ Id} γ h roots x d next :
  object_at h x d -> heap_closed (<[x := Some next]> h) ->
  tracing_state γ h roots ==∗ tracing_state γ (<[x := Some next]> h) roots.
Proof.
  iIntros (Hx Hclosed) "[(_ & %Hr & Hmap & Hroots) Hfacts]".
  have Hok : records h !! x = Some d by apply lookup_omap_id_Some.
  iDestruct (big_sepM_insert_acc _ _ _ _ Hok with "Hfacts") as "[Hd Hreplace]".
  iMod (ghost_map_update (Some next) with "Hmap Hd") as "[Hmap Hd]".
  iModIntro. iSplitL "Hmap Hroots".
  - rewrite /object_store. iFrame. iPureIntro. split; first done.
    intros y Hy. by apply live_insert, Hr.
  - rewrite /group_facts /records omap_insert /=. iApply ("Hreplace" with "Hd").
Qed.

Section Ownership.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  Lemma erase_edge w e rs :
    instance_of (view clearing_fields) w e = Some e ->
    tracing_state γ (catch_heap w) rs ==∗
      tracing_state γ (catch_heap (clear_context w e)) rs.
  Proof.
    intros He. destruct (context_instance _ _ _ He) as [_ [->|[->| ->]]].
    - by iIntros "$".
    - have Hedit : <[16 := Some (linked_record 33 false)]> (catch_heap w) =
        catch_heap (clear_context w 16) by rewrite /catch_heap insert_insert_eq.
      rewrite -Hedit. apply (traced_record_edit _ _ _ _ _ _ (report_record InvalidType w)).
      rewrite Hedit. apply catch_closed.
    - have Hedit : <[17 := Some (linked_record 39 false)]> (catch_heap w) =
        catch_heap (clear_context w 17).
      { rewrite /catch_heap (insert_insert_ne _ 17 16) // insert_insert_eq. }
      rewrite -Hedit. apply (traced_record_edit _ _ _ _ _ _ (report_record FailedGuard w)).
      rewrite Hedit. apply catch_closed.
  Qed.

  Lemma clear_graph w e err :
    instance_of (view clearing_fields) w e = Some e ->
    graph_state γ id (catch_heap w) err -∗ catch_extra γ w ==∗
    graph_state γ id (catch_heap (clear_context w e)) err ∗ catch_extra γ (clear_context w e).
  Proof.
    iIntros (He) "Hg Hextra". iDestruct "Hg" as (rs) "[Hs Hind]".
    iMod (erase_edge w e rs He with "[$Hs $Hextra]") as "[Hs $]".
    iModIntro. iExists rs. by iFrame.
  Qed.
End Ownership.
