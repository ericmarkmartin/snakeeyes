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

  Definition replace := reindex_binding work (λ a : Id * Z * Id, (a.1.1,Replace a.1.2 a.2)).
  Definition insert := reindex_binding work (λ a : Id * Z * Id, (a.1.1,Insert (Some a.1.2) a.2)).
  Definition append := reindex_binding work (λ a : Id * Id, (a.1,Insert None a.2)).
  Definition reverse := reindex_binding work (λ x : Id, (x,Reverse)).

  Lemma realize_replace : realizable replace.
  Proof. apply realize_reindex, realize_worker. Qed.
  Lemma realize_insert : realizable insert.
  Proof. apply realize_reindex, realize_worker. Qed.
  Lemma realize_append : realizable append.
  Proof. apply realize_reindex, realize_worker. Qed.
  Lemma realize_reverse : realizable reverse.
  Proof. apply realize_reindex, realize_worker. Qed.

  (* Subtract exactly the caller occurrence handed over to SetItem.
     A pending, unread or retained occurrence can never pay for it. *)
  Lemma steal w rs y :
    state_at w rs None -∗ hold y -∗
    ⌜(rs ∖ {[+ y +]}) ⊎ {[+ y +]} = rs⌝.
  Proof.
    iIntros "[Hw _] Hy".
    iDestruct (external cfg γ η δ ζ w rs None y with "Hw Hy") as %Hin.
    iPureIntro. multiset_solver.
  Qed.

  Lemma set_contract :
    ⊢ list_set_spec table active loan (@eq Z) (retained_handle γ) replace.
  Proof.
    iIntros "!>" (p i q xs x y w n -> Hxs) "[-> Hx] Hy Hw".
    iDestruct (reference_exact with "Hy") as "[%Hy Hy]". injection Hy as ->.
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (list_row cfg γ η δ ζ w rs None x xs Hxs with "Hw") as %[h Hrow].
    iDestruct (steal with "Hw Hy") as %Heq.
    cbn [id] in Heq.
    iAssert (state_at w ((rs ∖ {[+ y +]}) ⊎ {[+ y +]}) None) with "[Hw]" as "Hw".
    { by rewrite Heq. }
    rewrite /replace reindexed_effect.
    iApply (run_worker cfg γ η δ ζ profile w (rs ∖ {[+ y +]}) x h xs
      (Replace n y) _ Hrow with "Hw Hy").
    iIntros (Hstep) "Hw _". iExists _. iSplit; first by iPureIntro; exact Hstep.
    iSplitL "Hx"; first by iFrame. by iExists _.
  Qed.

  (* The two non-stealing operations differ only in how the position
     is supplied. Append takes the length at the time of this call. *)
  Lemma run_insert w x xs y where_ (Φ : api_result unit Id -> iProp Σ) :
    contents table ListPayload w x = Some xs ->
    loan y y -∗ active w None -∗
    (∀ out last, ⌜array_insert table x xs w (position xs where_) y out last⌝ -∗
      loan y y -∗ active last (pending out) -∗ Φ out) -∗
    run work (x,Insert where_ y) Φ.
  Proof.
    iIntros (Hxs) "[_ Hy] Hw Hk". iDestruct "Hw" as (rs) "Hw".
    iDestruct (list_row cfg γ η δ ζ w rs None x xs Hxs with "Hw") as %[h Hrow].
    iApply (run_worker cfg γ η δ ζ profile w rs x h xs (Insert where_ y) _ Hrow with "Hw Hy").
    iIntros (Hstep) "Hw Hy".
    iApply ("Hk" with "[] [Hy] [Hw]"); [iPureIntro; exact Hstep|by iFrame|by iExists rs].
  Qed.

  Lemma insert_contract :
    ⊢ list_insert_spec table active loan (@eq Z) insert.
  Proof.
    iIntros "!>" (p i q xs x y w n -> Hxs) "[-> Hx] [-> Hy] Hw".
    rewrite /insert reindexed_effect.
    iApply (run_insert w x xs y (Some n) _ Hxs with "[Hy] Hw"); first by iFrame.
    iIntros (out last Hstep) "Hy Hw". iExists last. by iFrame.
  Qed.

  Lemma append_contract :
    ⊢ Mutation.append_spec active loan table append.
  Proof.
    iIntros "!>" (p q x y xs w Hxs) "[-> Hx] [-> Hy] Hw".
    rewrite /append reindexed_effect.
    iApply (run_insert w x xs y None _ Hxs with "[Hy] Hw"); first by iFrame.
    iIntros (out last Hstep) "Hy Hw". iExists last. iSplit; first done. by iFrame.
  Qed.

  Lemma reverse_contract sort :
    ⊢ order_spec active loan table sort ReverseList reverse.
  Proof.
    iIntros "!>" (p x xs w Hxs) "[-> Hx] Hw".
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (list_row cfg γ η δ ζ w rs None x xs Hxs with "Hw") as %[h Hrow].
    rewrite /reverse reindexed_effect.
    iApply (run_worker cfg γ η δ ζ profile w rs x h xs Reverse _ Hrow with "Hw []"); first done.
    iIntros (Hstep) "Hw _". iExists (edit w x h (rev xs)). iSplit.
    - iPureIntro. inversion Hstep; subst; try discriminate. by apply Reversed.
    - iSplitL "Hx"; first by iFrame. by iExists rs.
  Qed.
End Lists.
