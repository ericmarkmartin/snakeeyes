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

From SnakeEyes.Runtime Require Import ListExchange GraphListExchange.
From SnakeEyes.Iris Require Import GraphListClient ListExchange.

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
  Local Notation invoke := (strong cfg reserve γ η δ ζ ListPayload).
  Local Notation same := (@eq (option Id)).
  Local Notation post := (exchange_post table active loan loan same (argument γ)).
  Local Notation evaluate := (reply cfg profile).

  (* Instantiate the entire client, including both data-dependent
     branches, with the three realizable bindings. *)
  Lemma execute w x xs i y :
    contents table ListPayload w x = Some xs ->
    loan x x -∗ loan y y -∗ active w None ==∗
    ∃ v, post x y x xs i y w v.
  Proof.
    iIntros (Hxs) "Hx Hy Hw".
    iPoseProof (run_exchange table active loan loan (@eq Z) same (λ _, emp%I)
      (λ w : state, live (heap w)) (λ _ : state, @id Id) (argument γ) (retained_handle γ)
      invoke (retain γ) put x i y x xs i y w eq_refl Hxs with "[] [] [] [] Hx Hy Hw") as "H".
    - iApply GraphListAccess.strong_contract.
    - iApply retain_contract.
    - iApply set_contract.
    - iIntros "!>" (p z) "$".
    - iMod (realize_strong cfg reserve γ η δ ζ ListPayload _ _ with "H") as (v) "H".
      iDestruct "H" as "[[_ H]|H]"; first by iExists v.
      iDestruct "H" as (h _) "[_ H]".
      iMod (realize_retain γ _ _ with "H") as (_) "H".
      iMod (realize_replace cfg γ η δ ζ profile _ _ with "H") as (status) "[_ H]". by iExists v.
  Qed.

  (* The same execution with its exact root accounting. A failed
     lookup preserves the original graph and acquires only the error
     root. A hit adds one independent root for the displaced item. *)
  Lemma counted_exchange w rs x h xs i y :
    row w x h xs ->
    let r := evaluate w x h xs i y in
    state_at w rs None -∗ hold y ==∗
    state_at r.2 (acquired rs r.1) (pending r.1) ∗ hold y ∗ success_refs hold r.1 ∗
      ⌜exchange table x xs i y w r.1 r.2⌝.
  Proof.
    iIntros (Hrow r) "Hw Hy".
    iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %(Hsafe & Hok & Hclosed).
    have Hxs := public_contents ops _ _ _ _ _ Hrow.
    have Hlive := contents_live cfg _ _ _ _ Hok Hclosed Hxs.
    iAssert ⌜live (heap w) y⌝%I as %Hy.
    { iDestruct "Hw" as "[(_ & _ & [Hs _] & _) _]". by iApply (sequence_root_live with "Hs Hy"). }
    have Hr := reply_correct cfg profile w x h xs i y Hrow Hlive Hy.
    iFrame "%".
    rewrite /r /reply. destruct (at_index xs i) as [old|] eqn:Hi.
    - iApply (keep_replaced cfg γ η δ ζ profile _ _ _ _ _ _ _ _ Hrow Hi with "Hw Hy").
    - iMod (GraphList.fail cfg γ η δ ζ w rs _ (index_live reserve w Hsafe) with "Hw") as "Hw".
      iModIntro. by iFrame.
  Qed.
End Lists.
