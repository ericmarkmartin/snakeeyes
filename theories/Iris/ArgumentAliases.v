From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Methods VectorArguments
  VectorCall VectorCases ObjectArguments ArgumentAliases.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods RootList Tracing GraphPins GraphBootstrap MethodGraph
  Realization RealizeResult BindingScope ArgumentList ObjectArguments VectorCall
  ObjectVector AliasGraph VectorCases.

Section Words.
  Context {H : Type}.
  Variable p n : H.

  Definition words c :=
    match c with Echo => [(p,4);(p,4);(p,4)] | _ => [(p,6);(n,9);(p,6)] end.
  Definition inputs c :=
    match c with Echo => [(p,4)] | _ => [(p,6);(n,9)] end.

  Lemma words_covered c : covers (inputs c) (words c).
  Proof. destruct c; intros q; simpl; rewrite !elem_of_cons; tauto. Qed.

  Lemma actual_words c : (words c).*2 = actual_ids c.
  Proof. by destruct c. Qed.
End Words.

Lemma frame_covered c x : x ∈ vector_ids c -> x ∈ loan_ids c.
Proof. destruct c; simpl; rewrite !elem_of_cons; tauto. Qed.

Lemma excludes_descriptor c (rs : gmultiset nat) :
  5 ∉ rs -> 5 ∉ rs ⊎ list_to_set_disj (vector_ids c).
Proof.
  rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
  destruct c; simpl; rewrite !elem_of_cons elem_of_nil; naive_solver.
Qed.

Lemma keep_result c (rs : gmultiset nat) :
  with_alias c (rs ⊎ list_to_set_disj (vector_ids c)) =
    with_alias c rs ⊎ list_to_set_disj (vector_ids c).
Proof. unfold with_alias. destruct (alias_result c); [multiset_solver|done]. Qed.

Definition vector_input c := (target_id c, @None nat, VectorArgs (tail_ids c) []).

Section Worker.
  Context `{!objectsG Σ nat, !ghost_varG Σ (vector_world * option vector_error)}.
  Variable γ : object_names.
  Variable η : gname.
  Definition call_state w e rs :=
    (tracing_state γ (heap_of vm w) rs ∗ ghost_var η 1 (w,e))%I.
  Local Notation refs := (list_roots γ).
  Local Notation result := (api_result nat vector_error).
  Local Notation success := (success_refs (root γ)).

  (* A partial service for exactly the selected calls. Its successful
     executions are witnessed below by updates to the authoritative
     graph, the root multiset and the world/exception cell. *)
  Definition worker : binding Σ (nat * option nat * vector_args nat) result.
  Proof.
    refine {| run := λ a Φ, (∃ c rs, ⌜a = vector_input c ∧ 5 ∉ rs⌝ ∗
      call_state (initial_call c) None rs ∗ refs (vector_ids c) ∗
      (call_state (final_call c) (pending (alias_result c)) (with_alias c rs) -∗
        refs (vector_ids c) -∗ success (alias_result c) -∗ retirement γ c -∗ Φ (alias_result c)))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (c rs Ha) "(Hw & Hargs & H)".
    iExists c, rs. iFrame. iSplit; first done.
    iIntros "Hw Ha Hr Hd". by iApply ("Hk" with "(H Hw Ha Hr Hd)").
  Defined.

  Lemma worker_realized : realizable worker.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (c rs [_ H5]) "([Hs Hv] & Ha & Hk)".
    iMod (update_alias γ c rs H5 with "Hs Ha") as "(Hs & Ha & Hr & Hd)".
    iMod (ghost_var_update (final_call c,pending (alias_result c)) with "Hv") as "Hv".
    iModIntro. iExists (alias_result c). iApply ("Hk" with "[Hs Hv] Ha Hr Hd"). by iFrame.
  Qed.

  Definition adapter c := objargs γ (alias_kind c) worker.

  Lemma adapter_realized c : realizes_with (adapter c) success.
  Proof. exact (realize_objargs_with γ (alias_kind c) worker worker_realized). Qed.

  Definition after_runtime c rs w err := call_state w err (with_alias c rs).

  Lemma run_alias c rs :
    5 ∉ rs ->
    call_state (initial_call c) None rs -∗ refs (loan_ids c) -∗
    run_effect (after_runtime c rs) (adapter c) (actual_ids c)
      (invoke_objects vm (alias_kind c) (actual_ids c)) (initial_call c)
      (λ _ _, refs (loan_ids c) ∗ retirement γ c)%I.
  Proof.
    iIntros (H5) "[Hs Hv] Hl".
    iAssert (⌜Forall (live (heap_of vm (initial_call c))) (vector_ids c)⌝)%I as %Hlive.
    { iDestruct "Hs" as "[Hs _]".
      iDestruct (list_roots_live with "Hs Hl") as %Hlive.
      iPureIntro. apply Forall_forall. intros x Hx.
      eapply Forall_forall; [exact Hlive|by apply frame_covered]. }
    iMod (pin γ _ _ _ Hlive with "Hs") as "[Hs Ha]". iModIntro.
    rewrite (pass_ready _ _ _ _ _ _ _ (proj1 (alias_route c))).
    iExists c, (rs ⊎ list_to_set_disj (vector_ids c)).
    iSplit; first by iPureIntro; split; [done|apply excludes_descriptor].
    iFrame "Ha". iSplitL "Hs Hv". { by iFrame. }
    iIntros "[Hs Hv] Ha Hr Hd". iFrame "Hr".
    iEval (rewrite keep_result) in "Hs".
    iMod (balanced with "Hs Ha") as "Hs".
    iModIntro. iExists (final_call c). iSplit.
    - iPureIntro. by apply (alias_trace c).
    - by iFrame.
  Qed.

  Theorem publish_alias c rs :
    5 ∉ rs ->
    call_state (initial_call c) None rs -∗ refs (loan_ids c) ==∗
    success (alias_result c) ∗ (refs (loan_ids c) ∗ retirement γ c) ∗
      call_state (final_call c) (pending (alias_result c)) (with_alias c rs).
  Proof.
    iIntros (H5) "Hw Hl".
    iPoseProof (run_alias c rs H5 with "Hw Hl") as "H".
    iApply (realize_effect_at _ _ _ _ _ _ _ _ _ (adapter_realized c) (alias_trace c) with "H").
  Qed.
End Worker.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_varG Σ (vector_world * option vector_error)}.
  Definition loan_roots c := list_to_set_disj (loan_ids c) : gmultiset nat.

  Lemma start_alias c :
    ⊢ |==> ∃ γ η, call_state γ η (initial_call c) None (loan_roots c) ∗
      list_roots γ (loan_ids c).
  Proof.
    have Hlive : Forall (live (heap_of vm (initial_call c))) (loan_ids c).
    { destruct c; [constructor; [by exists (vm_obj 7)|constructor]| |];
        constructor; [by exists (vm_obj 3)|constructor; [by exists (vm_obj 7)|constructor]|
          by exists (vm_obj 3)|constructor; [by exists (vm_obj 7)|constructor]]. }
    iMod (bootstrap_graph (heap_of vm (initial_call c)) ∅ (vm_closed _))
      as (γ) "(Hs & _ & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (pin γ _ _ _ Hlive with "Hs") as "[Hs Hl]".
    iEval (rewrite left_id_L) in "Hs".
    iMod (ghost_var_alloc (initial_call c,@None vector_error)) as (η) "Hv".
    iModIntro. iExists γ, η. by iFrame.
  Qed.

  Theorem closed_alias c :
    ⊢ |==> ∃ γ η, success_refs (root γ) (alias_result c) ∗
      list_roots γ (loan_ids c) ∗ retirement γ c ∗
      call_state γ η (final_call c) (pending (alias_result c)) (with_alias c (loan_roots c)).
  Proof.
    iMod (start_alias c) as (γ η) "[Hs Hl]".
    iMod (publish_alias γ η c (loan_roots c) with "Hs Hl") as "(Hr & [Hl Hd] & Hs)".
    { rewrite /loan_roots elem_of_list_to_set_disj. destruct c; set_solver. }
    iModIntro. iExists γ, η. by iFrame.
  Qed.

  (* The second call begins in the mutated world. Give the caller's
     original receiver and name back to the store. Exactly two strong
     references to the receiver remain, one from each result. *)
  Theorem twice_retained :
    ⊢ |==> ∃ γ η, call_state γ η (final_call Rebound) None ({[+ 6 +]} ⊎ {[+ 6 +]}) ∗
      root γ 6 ∗ root γ 6 ∗ retired γ 5.
  Proof.
    iMod (closed_alias (Initial VectorSuccess)) as (γ η) "(Hr & Hl & Hd & Hw)".
    iMod (publish_alias γ η Rebound ({[+ 6 +]} ⊎ {[+ 9 +]} ⊎ {[+ 6 +]})
      with "[Hw] Hl") as "(Hr' & [Hl _] & [Hs Hv])".
    - multiset_solver.
    - have Hr0 : loan_roots (Initial VectorSuccess) = {[+ 6 +]} ⊎ {[+ 9 +]}.
      { by rewrite /loan_roots /loan_ids !list_to_set_disj_cons list_to_set_disj_nil right_id_L. }
      iEval (rewrite Hr0) in "Hw". done.
    - iDestruct "Hl" as "(Hx & Hn & _)".
      iEval (rewrite /with_alias /=) in "Hs".
      have Horder : ({[+ 6 +]} ⊎ {[+ 9 +]} ⊎ {[+ 6 +]} ⊎ {[+ 6 +]} : gmultiset nat) =
        {[+ 6 +]} ⊎ {[+ 6 +]} ⊎ {[+ 6 +]} ⊎ {[+ 9 +]} by multiset_solver.
      iEval (rewrite Horder) in "Hs".
      iMod (traced_drop with "Hs Hn") as "Hs". iMod (traced_drop with "Hs Hx") as "Hs".
      iModIntro. iExists γ, η. by iFrame.
  Qed.
End Examples.
