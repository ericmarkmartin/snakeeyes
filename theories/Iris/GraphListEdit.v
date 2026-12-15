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

  (* The displaced item is live and rooted in the updated world.
     This step exposes the exact point at which a release callback
     would start, including when input, old item and list coincide. *)
  Lemma swap w rs x h xs i old y :
    row w x h xs -> at_index xs i = Some old ->
    state_at w (rs ⊎ {[+ y +]}) None -∗ hold y ==∗
    state_at (edit w x h (replace_at xs i y)) (rs ⊎ {[+ old +]}) None ∗ hold old.
  Proof.
    iIntros (Hrow Hi) "Hw Hy".
    iDestruct (open_list cfg γ η δ ζ _ _ _ _ _ Hrow with "Hw") as "(Hs & Hd & Hput)".
    iMod (replace_list ops _ _ _ _ _ _ _ i old y Hi with "Hs Hd Hy")
      as "(Hs & Hd & $ & _)".
    have Heq : exchanged (roots w (rs ⊎ {[+ y +]})) y (Some old) =
        roots w (rs ⊎ {[+ old +]}) by rewrite /exchanged /total; multiset_solver.
    iEval (rewrite Heq) in "Hs".
    by iApply ("Hput" $! (replace_at xs i y) (rs ⊎ {[+ old +]}) with "Hs Hd").
  Qed.

  Lemma grow w rs x h xs i y :
    row w x h xs ->
    state_at w rs None -∗ hold y ==∗
    state_at (edit w x h (insert_at xs i y)) rs None ∗ hold y.
  Proof.
    iIntros (Hrow) "Hw Hy".
    iDestruct (open_list cfg γ η δ ζ _ _ _ _ _ Hrow with "Hw") as "(Hs & Hd & Hput)".
    iMod (insert_list ops _ _ _ _ _ _ _ i y with "Hs Hd Hy") as "(Hs & Hd & $ & _)".
    by iApply ("Hput" $! (insert_at xs i y) rs with "Hs Hd").
  Qed.

  Lemma reverse w rs x h xs :
    row w x h xs -> state_at w rs None ==∗ state_at (edit w x h (rev xs)) rs None.
  Proof.
    iIntros (Hrow) "Hw".
    iDestruct (open_list cfg γ η δ ζ _ _ _ _ _ Hrow with "Hw") as "(Hs & Hd & Hput)".
    iMod (reverse_list ops (λ _ _ _ _, False) with "Hs Hd") as "(Hs & Hd & _)".
    by iApply ("Hput" $! (rev xs) rs with "Hs Hd").
  Qed.

  Variable profile : edit_profile cfg.
  Local Notation reply := (GraphListEdit.execute cfg profile).
  Local Notation before rs cmd := (with_indicator rs (stolen cmd)).
  Local Notation exc := (index_id (missing profile)).

  Lemma input_valid w rs cmd :
    state_at w rs None -∗ resource (input cmd) -∗ ⌜input_live w cmd⌝.
  Proof.
    iIntros "[(_ & _ & [Hs _] & _) _] Hy".
    rewrite /input_live. destruct (input cmd) as [y|]; last done.
    by iApply (sequence_root_live with "Hs Hy").
  Qed.

  Lemma update w rs x h xs cmd :
    row w x h xs ->
    let out := reply w x h xs cmd in
    state_at w (before rs cmd) None -∗ resource (input cmd) ==∗
    state_at out.2 rs (pending out.1) ∗ resource (returned cmd).
  Proof.
    iIntros (Hrow out) "Hw Hy".
    iDestruct (sound with "Hw") as %(Hsafe & _).
    rewrite /out. destruct cmd as [i y|where_ y|].
    - rewrite /GraphListEdit.execute. destruct (at_index xs i) as [old|] eqn:Hi.
      + iMod (swap w rs x h xs i old y Hrow Hi with "Hw Hy") as "[Hw Hold]".
        iMod (consume cfg γ η δ ζ with "Hw Hold") as "Hw". by iFrame.
      + iMod (consume cfg γ η δ ζ w rs None y with "Hw Hy") as "Hw".
        iMod (GraphList.fail cfg γ η δ ζ w rs exc (index_live _ _ Hsafe) with "Hw") as "Hw".
        by iFrame.
    - rewrite /GraphListEdit.execute. destruct (admit_size profile _ _ _).
      + by iApply (grow w rs x h xs (position xs where_) y Hrow with "Hw Hy").
      + iMod (GraphList.fail cfg γ η δ ζ w rs _ (memory_live _ _ Hsafe) with "Hw") as "Hw".
        by iFrame.
    - iMod (reverse w rs x h xs Hrow with "Hw") as "Hw". by iFrame.
  Qed.

  (* A writable list is resolved in the current world. Input and output
     permissions are different for borrowed and stolen arguments. *)
  Definition worker : binding Σ (Id * request Id) (api_result unit Id).
  Proof.
    refine {| run := λ a Φ, (∃ w rs h xs, let out := reply w a.1 h xs a.2 in
      ⌜row w a.1 h xs⌝ ∗ state_at w (before rs a.2) None ∗ resource (input a.2) ∗
      (state_at out.2 rs (pending out.1) -∗ resource (returned a.2) -∗ Φ out.1))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs Hrow) "(Hw & Hy & H)".
    iExists w,rs,h,xs. iFrame. iSplit; first done.
    iIntros "Hw Hy". iApply "Hk". by iApply ("H" with "Hw Hy").
  Defined.

  Lemma realize_worker : realizable worker.
  Proof.
    iIntros ([x cmd] Φ) "H". iDestruct "H" as (w rs h xs Hrow) "(Hw & Hy & H)".
    iMod (update w rs x h xs cmd Hrow with "Hw Hy") as "[Hw Hy]".
    iModIntro. iExists (reply w x h xs cmd).1. by iApply ("H" with "Hw Hy").
  Qed.

  Lemma run_worker w rs x h xs cmd (Φ : api_result unit Id -> iProp Σ) :
    row w x h xs ->
    let out := reply w x h xs cmd in
    state_at w (before rs cmd) None -∗ resource (input cmd) -∗
    (⌜action cfg w x xs cmd out.1 out.2⌝ -∗
      state_at out.2 rs (pending out.1) -∗ resource (returned cmd) -∗ Φ out.1) -∗
    run worker (x,cmd) Φ.
  Proof.
    iIntros (Hrow out) "Hw Hy Hk".
    iDestruct (sound with "Hw") as %(_ & Hok & Hclosed).
    iDestruct (input_valid with "Hw Hy") as %Hin.
    have Hxs := published_items_live _ _ _ _ _ Hclosed (Hok _ _ _ Hrow).
    have Hstep := correct cfg profile w x h xs cmd Hrow Hxs Hin.
    iExists w,rs,h,xs. iFrame. iSplit; first done. by iApply "Hk".
  Qed.
End Lists.
