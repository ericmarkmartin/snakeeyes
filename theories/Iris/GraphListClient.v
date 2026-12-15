From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Mutation
  SequenceStorage SequenceProducts HintExample ArrayDrainExample ArraySchedule GraphCollection
  GraphCollectionAPI SnapshotRetirement GraphList.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage QueueSchedule
  Reference Methods GraphHandles GraphIndicator GraphRoots CountedGraph GraphCollection
  GraphCollectionDrop GraphReclaim.

From SnakeEyes.Runtime Require Import GraphIndex GraphListEdit.
From SnakeEyes.Iris Require Import OperatorPhase Realization GraphList.

From SnakeEyes.Iris Require Import Array Mutation Argument RealizeEffects DependentEffect
  GraphListAccess GraphListEdit.

From SnakeEyes.Runtime Require Import GraphTuple.
From SnakeEyes.Iris Require Import GraphListAPI GraphIndex.

Section Lists.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation roots w rs := (total rs (retained w) (waiting w)).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (i : Z) (xs ys : list Id) (h : sequence_header Id).
  Local Notation state_at := (managed cfg γ η δ ζ).
  Local Notation resource := (accepted_ref hold).
  Implicit Types (cmd : request Id).
  Variable profile : edit_profile cfg.
  Local Notation work := (GraphListEdit.worker cfg γ η δ ζ profile).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation reserve := (missing profile).
  Local Notation answer xs i := (tuple_answer (index_id reserve) (at_index xs i)).
  Local Notation put := (GraphListAPI.replace cfg γ η δ ζ profile).
  Local Notation grow := (GraphListAPI.append cfg γ η δ ζ profile).
  Local Notation flip := (GraphListAPI.reverse cfg γ η δ ζ profile).

  (* Replay both existing client rules against realizable bindings. *)
  Lemma retain_set w x xs i y :
    contents table ListPayload w x = Some xs ->
    loan x x -∗ loan y y -∗ active w None ==∗
    ∃ out after, ⌜list_replace table x xs w i y out after⌝ ∗
      loan y y ∗ loan x x ∗ active after (pending out).
  Proof.
    iIntros (Hxs) "Hx Hy Hw".
    iPoseProof (run_retain_set table active loan (@eq Z) (argument γ) (retained_handle γ)
      (retain γ) put x i y xs x y w i eq_refl Hxs with "[] [] Hx Hy Hw") as "H".
    - iApply retain_contract.
    - iApply set_contract.
    - iMod (realize_retain γ _ _ with "H") as (_) "H".
      iMod (realize_replace cfg γ η δ ζ profile _ _ with "H") as (out) "H".
      iDestruct "H" as (after Hstep) "[[Hy Hx] Hw]".
      iModIntro. iExists out,after. by iFrame.
  Qed.

  Lemma append_reverse w x xs y :
    contents table ListPayload w x = Some xs ->
    loan x x -∗ loan y y -∗ active w None ==∗
    ∃ out, append_reverse_post active loan table x y x y xs w out.
  Proof.
    iIntros (Hxs) "Hx Hy Hw".
    iPoseProof (run_append_reverse active loan table (λ _ _ _ _, False)
      grow flip x y x y xs w Hxs with "[] [] Hx Hy Hw") as "H".
    - iApply append_contract.
    - iApply reverse_contract.
    - iMod (realize_append cfg γ η δ ζ profile _ _ with "H") as ([u|e]) "H".
      + by iApply (realize_reverse cfg γ η δ ζ profile with "H").
      + by iExists (Raised e).
  Qed.

  (* The exact rules keep the aggregate table and account separately
     for the promoted old root and the extra input root. *)
  Lemma duplicate w rs err x :
    state_at w rs err -∗ hold x ==∗ state_at w (rs ⊎ {[+ x +]}) err ∗ hold x ∗ hold x.
  Proof.
    iIntros "[Hw Hr] Hx".
    iAssert ⌜live (heap w) x⌝%I as %Hlive.
    { iDestruct "Hw" as "(_ & _ & [Hs _] & _)". by iApply (sequence_root_live with "Hs Hx"). }
    iPoseProof (GraphIndex.run_promote cfg γ η δ ζ w rs err (Some x) (Some x)
      (conj Hlive eq_refl) with "Hw") as "H".
    iMod (realize_pin γ _ _ with "H") as (r) "[Hnew Hw]".
    iDestruct "Hnew" as (p _) "[_ Hnew]". iModIntro. by iFrame.
  Qed.

  Lemma read w rs x xs i :
    contents table ListPayload w x = Some xs ->
    state_at w rs None ==∗
    state_at w (acquired rs (answer xs i)) (pending (answer xs i)) ∗
      success_refs hold (answer xs i).
  Proof.
    iIntros (Hxs) "[Hw Hr]".
    iPoseProof (counted_read cfg reserve γ η δ ζ ListPayload w rs x xs i Hxs with "Hw")
      as "H".
    iMod (realize_strong cfg reserve γ η δ ζ ListPayload _ _ with "H") as (r) "[Href Hw]".
    iModIntro. iSplitL "Hw Hr"; first by iFrame.
    destruct (at_index xs i) as [y|]; last done. by iDestruct "Href" as (p _) "[_ $]".
  Qed.

  Lemma keep_replaced w rs x h xs i old y :
    row w x h xs -> at_index xs i = Some old ->
    state_at w rs None -∗ hold y ==∗
    state_at (edit w x h (replace_at xs i y)) (rs ⊎ {[+ old +]}) None ∗ hold y ∗ hold old.
  Proof.
    iIntros (Hrow Hi) "Hw Hy".
    have Hxs := public_contents ops _ _ _ _ _ Hrow.
    iMod (read w rs x xs i Hxs with "Hw") as "H".
    iEval (rewrite Hi) in "H". iDestruct "H" as "[Hw $]".
    iMod (duplicate w (rs ⊎ {[+ old +]}) None y with "Hw Hy") as "(Hw & $ & Hnew)".
    iMod (GraphListEdit.update cfg γ η δ ζ profile w (rs ⊎ {[+ old +]}) x h xs
      (Replace i y) Hrow with "Hw Hnew") as "[Hw _]".
    by iEval (rewrite /GraphListEdit.execute Hi) in "Hw".
  Qed.

  Lemma still_private w rs x h ys :
    disposable cfg w rs None x -> disposable cfg (edit w x h ys) rs None x.
  Proof.
    intros [Hprivate [Hfree Hiso]]. split; first done. split; first done.
    intros z d Hne Hrow. rewrite /object_at /heap /edit /put_payload /= lookup_insert_ne in Hrow;
      last done. exact (Hiso z d Hne Hrow).
  Qed.

  Lemma keep_after_retirement w rs x h xs i old y :
    row w x h xs -> at_index xs i = Some old -> x ≠ old ->
    disposable cfg w rs None x ->
    let mid := edit w x h (replace_at xs i y) in
    state_at w (rs ⊎ {[+ x +]}) None -∗ hold x -∗ hold y ==∗
    state_at (reclaim mid x) (rs ⊎ {[+ old +]}) None ∗ retired γ x ∗ hold y ∗ hold old.
  Proof.
    iIntros (Hrow Hi Hne Hdisp mid) "Hw Hx Hy".
    iMod (keep_replaced w _ x h xs i old y Hrow Hi with "Hw Hy") as "(Hw & $ & $)".
    have Heq : (rs ⊎ {[+ x +]}) ⊎ {[+ old +]} = (rs ⊎ {[+ old +]}) ⊎ {[+ x +]}
      by multiset_solver.
    iEval (rewrite Heq) in "Hw".
    iMod (consume cfg γ η δ ζ mid _ None x with "Hw Hx") as "Hw".
    iApply (remove_row cfg γ η δ ζ mid _ _ x h ListPayload _ (changed _ _ _ _)
      with "Hw"). apply still_private. by apply disposable_extra.
  Qed.
End Lists.
