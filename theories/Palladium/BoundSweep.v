From Stdlib Require Import Lia String.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Methods Collection Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing.
From SnakeEyes.Palladium Require Import ExpressionFrame SuspendedRoots SavedGlobalModel
  BoundGraph BoundProgram BoundReach BoundTrace.

Lemma unregistered_small obj history :
  obj < 20 -> registered_method obj history = None.
Proof.
  intros Hsmall. induction history as [|old rest IH]; first done.
  cbn [registered_method]. rewrite (proj2 (Nat.eqb_neq _ _)); [exact IH|unfold fresh_wrapper; lia].
Qed.

(* Alter just the saved temporary. Other roots can include the code
   objects, caller, names, receiver and the replacement function. If
   none separately protects 5 or an older wrapper, the original
   function lives exactly because of the new wrapper. *)
Theorem wrapper_root_matters history rs :
  let h := method_heap (EchoInstalled,PickInstalled::history) in
  let saved := suspended_roots (suspended_method history) in
  rooted h rs -> (∀ x, x ∈ rs -> x < 20 ∧ x ≠ 5) ->
  live (sweep h (rs ⊎ list_to_set_disj saved)) 5 ∧
  ¬ live (sweep h (rs ⊎ list_to_set_disj [12;3;2])) 5.
Proof.
  intros h saved Hroots Hsmall.
  have Hvalid : Forall (live h) saved.
  { unfold saved. rewrite method_roots. constructor.
    - exists (method_record 0 5 2). exact (latest_wrapper EchoInstalled PickInstalled history).
    - unfold h. constructor; first (exists (global_plain []); rewrite /object_at prior_entries; [done|lia]).
      constructor; first (exists (global_plain [4;11]); rewrite /object_at prior_entries; [done|lia]).
      constructor; [exists global_receiver; rewrite /object_at prior_entries; [done|lia]|done]. }
  have Hmore (xs : list nat) : xs ⊆ saved -> rooted h (rs ⊎ list_to_set_disj xs).
  { intros Hsub x. rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
    intros [Hx|Hx]; first by apply Hroots. eapply Forall_forall; first exact Hvalid.
    by apply Hsub. }
  split.
  - apply old_function_sweep; first by apply Hmore.
    right. exists (fresh_wrapper history). split.
    + unfold saved. rewrite method_roots gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
      right. by left.
    + cbn [registered_method]. by rewrite Nat.eqb_refl.
  - rewrite old_function_sweep; last by apply Hmore; unfold saved; rewrite method_roots; set_solver.
    have Hother x : x ∈ rs ⊎ list_to_set_disj [12;3;2] -> x < 20 ∧ x ≠ 5.
    { rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
      intros [Hx|Hx]; [by apply Hsmall|set_solver by lia]. }
    intros [Hfive|(obj & Hobj & Hreg)].
    + by destruct (Hother 5 Hfive) as [_ Hbad].
    + by rewrite (unregistered_small _ _ (proj1 (Hother _ Hobj))) in Hreg.
Qed.

Section Trace.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable rs : gmultiset nat.
  Variable phase : binding_state.
  Variable history : method_history.
  Local Notation h := (method_heap (EchoInstalled,phase::history)).
  Local Notation clean := (sweep h rs).
  Local Notation saved := (suspended_roots (suspended_method history)).
  Local Notation fn := (selected_target phase).
  Local Notation target := (Target fn (Some 2)).
  Local Notation adapter := (method_bodies (BoundForward fn)).

  (* Sweep the graph under exactly the suspended frame's ledger.
     Both captured edges and the forwarding frame's complete pool
     survive. The stack language itself adds no collection step. *)
  Lemma sweep_method_frame :
    tracing_state γ h rs -∗ list_roots γ saved -∗ list_roots γ method_codes ==∗
    tracing_state γ clean rs ∗ retired_facts γ (candidates h rs) ∗
    list_roots γ saved ∗ list_roots γ method_codes ∗
    ⌜represents_target clean 0 (fresh_wrapper history) target ∧
      Forall (live clean) (body_roots adapter)⌝.
  Proof.
    iIntros "Hs Hsaved Hcodes".
    iMod (sweep_suspended _ _ _ (suspended_method history) with "Hs Hsaved")
      as "([Hs Hfacts] & Hdead & Hsaved & %Hlive)".
    iDestruct (list_roots_live with "Hs Hcodes") as %Hcodes.
    iDestruct (store_closed with "Hs") as %Hclosed.
    iModIntro. iFrame. iPureIntro.
    rewrite method_roots Forall_cons in Hlive.
    destruct Hlive as [(d & Hd) _]. apply sweep_record in Hd as [_ Hmark].
    have Hrep : represents_target clean 0 (fresh_wrapper history) target.
    { apply sweep_record. split; [apply latest_wrapper|done]. }
    destruct (represented_live _ _ _ _ Hclosed Hrep) as [Hf Hself].
    split; first done. constructor.
    - eapply Forall_forall; first exact Hcodes. unfold method_codes. right. by left.
    - constructor; first done. by constructor.
  Qed.
End Trace.
