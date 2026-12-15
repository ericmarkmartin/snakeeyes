From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed GraphTuple
  SequenceStorage SequenceProducts HintExample ArrayDrainExample ArraySchedule GraphCollection
  GraphCollectionAPI GraphIndex.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage QueueSchedule
  Reference OptionalObject Publication Array ArrayAcquire Loan StorageRead Realization GraphHandles
  GraphIndicator GraphRoots CountedGraph GraphTuple GraphCollection GraphCollectionAPI.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation exc := (index_id reserve).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation same := (@eq (option Id)).
  Local Notation address := (λ _ : state, @id Id).
  Local Notation valid := (λ w : state, live (heap w)).
  Local Notation counted := (count cfg γ η δ ζ).
  Local Notation active := (runtime cfg γ η δ ζ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation answer xs i := (tuple_answer exc (at_index xs i)).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (k : array_kind)
    (i : Z) (xs : list Id).

  Definition borrow k := loan_binding (storage_read (λ w rs, counted w rs None) (probe cfg k))
    (checked_item γ δ exc).
  Definition strong k := acquire (borrow k) (graph_pin γ).

  Lemma realize_borrow k : realizable (borrow k).
  Proof. apply realize_loan; [apply realize_storage_read|apply realize_checked_item]. Qed.

  Lemma realize_strong k : realizable (strong k).
  Proof. apply realize_acquire; [apply realize_borrow|apply realize_pin]. Qed.

  Lemma run_borrow k w rs x xs i :
    contents table k w x = Some xs ->
    counted w rs None -∗ run (borrow k) (x,i) (λ v,
      ⌜current_borrow same valid address w (at_index xs i) v⌝ ∗
      counted w rs (pending (answer xs i)))%I.
  Proof.
    iIntros (Hrow) "Hw".
    iApply (run_storage_read (λ w rs, counted w rs None) (probe cfg k)
      w rs _ _ _ (probe_at cfg k w x xs i Hrow) with "Hw").
    iIntros "Hw". destruct (at_index xs i) as [y|] eqn:Hi.
    - iSplit; last done.
      iDestruct "Hw" as "(_ & _ & ((%Hok & [%Hclosed _] & _) & _) & _)".
      iPureIntro. split; last done.
      apply (contents_live cfg k w x xs Hok Hclosed Hrow). by eapply index_member.
    - iAssert ⌜safe cfg w⌝%I as %Hsafe. { iDestruct "Hw" as "[$ _]". }
      iPoseProof (install_error cfg γ η δ ζ rs w exc (index_live reserve w Hsafe)
        with "Hw") as "H".
      iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw". by iFrame.
  Qed.

  Lemma run_promote w rs err obj v :
    current_borrow same valid address w obj v ->
    counted w rs err -∗ run (graph_pin γ) v (λ r,
      optional_owned same loan obj r ∗ counted w (with_indicator rs obj) err)%I.
  Proof.
    iIntros (Hv) "Hw". destruct obj as [y|]; last first.
    { change (v = None) in Hv. subst v. by iFrame. }
    destruct Hv as [Hy ->].
    iDestruct "Hw" as "(%Hsafe & Hw & ((%Hok & Hs & Hmap) & Hr) & He)".
    iExists (heap w),(total (with_indicator rs err) (retained w) (waiting w)).
    iFrame "Hs". iSplit; first done. iIntros "Hs Hy".
    iSplitL "Hy"; first by iExists y; iFrame.
    have Heq : total (with_indicator rs err) (retained w) (waiting w) ⊎ {[+ y +]} =
      total (with_indicator (with_indicator rs (Some y)) err) (retained w) (waiting w)
      by destruct err; rewrite /total /with_indicator; multiset_solver.
    iEval (rewrite Heq) in "Hs". by iFrame.
  Qed.

  Lemma counted_read k w rs x xs i :
    contents table k w x = Some xs ->
    counted w rs None -∗ run (strong k) (x,i) (λ v,
      optional_owned same loan (at_index xs i) v ∗
      counted w (acquired rs (answer xs i)) (pending (answer xs i)))%I.
  Proof.
    iIntros (Hrow) "Hw".
    iPoseProof (run_borrow k w rs x xs i Hrow with "Hw") as "H".
    iApply (run_wand (borrow k) with "H"). iIntros (v) "[%Hv Hw]".
    iPoseProof (run_promote _ _ _ _ _ Hv with "Hw") as "H".
    by destruct (at_index xs i).
  Qed.

  Lemma borrowed_contract k :
    ⊢ read_spec table active loan loan (@eq Z) same valid address k false (borrow k).
  Proof.
    iIntros "!>" (p i xs x w n -> Hrow) "[-> Hx] Hw".
    iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_borrow k w rs x xs n Hrow with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[%Hv Hw]".
    iSplitL "Hx"; first by iFrame. iExists (answer xs n),w.
    iSplit; first by iPureIntro; apply (read_exact cfg reserve).
    iSplitR "Hw"; last by iExists rs.
    by destruct (at_index xs n).
  Qed.

  Lemma promote_contract :
    ⊢ promote_spec active same loan valid address (graph_pin γ).
  Proof.
    iIntros "!>" (v obj w err Hv) "Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_promote w rs err obj v Hv with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[$ Hw]". by iExists _.
  Qed.

  Lemma strong_contract k :
    ⊢ read_spec table active loan loan (@eq Z) same valid address k true (strong k).
  Proof.
    iApply (acquire_read_spec table active loan hold (@eq Z) valid k (borrow k) (graph_pin γ)
      with "[] []"); [iApply borrowed_contract|iApply promote_contract].
  Qed.
End Graph.
