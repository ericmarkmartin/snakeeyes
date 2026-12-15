From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts GraphCollection GraphCollectionAPI GraphList GraphCopy.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ObjectCall
  SequenceStorage SequenceProducts QueueSchedule GraphHandles GraphIndicator
  GraphRoots CountedGraph GraphCollection GraphList Loan StorageRead
  Publication Realization RealizePublication RealizeOwned.

From SnakeEyes.Runtime Require Import Slices GraphSlice.
From SnakeEyes.Iris Require Import Slices GraphCopy.

Section Slice.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable empty : option Id.
  Variable k : array_kind.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation state_at := (managed cfg γ η δ ζ).
  Local Notation active := (GraphCopy.runtime cfg γ η δ ζ empty).
  Local Notation operation := (decode cfg empty k).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Local Notation cmd := (GraphSlice.command cfg empty k).

  Definition read := GraphCopy.entry cfg γ η δ ζ operation.

  Lemma realize_read : realizable read.
  Proof. apply GraphCopy.realize_entry. Qed.

  Lemma counted_slice w rs x xs i j :
    cached cfg empty w -> contents table k w x = Some xs ->
    let reply := run_copy w (cmd w x xs i j) in
    state_at w rs None ==∗
    state_at reply.2 (acquired rs reply.1) (pending reply.1) ∗ success_refs hold reply.1.
  Proof.
    intros Hcached Hxs reply. iIntros "Hw".
    iDestruct (GraphList.sound with "Hw") as %(_ & Hok & Hclosed).
    iApply (GraphCopy.counted_call cfg γ η δ ζ operation w rs (x,i,j) (cmd w x xs i j)
      (GraphSlice.select cfg empty k w x xs i j Hxs) with "Hw").
    by apply valid_command.
  Qed.

  Variable base : slice_model state Id Id.
  Local Notation m := (GraphSlice.model cfg empty base).
  Local Notation call x i j := (slice_get m (PayloadSlice k) x i j).

  Lemma get_contract :
    ⊢ get_spec m active loan (@eq Z) (PayloadSlice k) read.
  Proof.
    iIntros "!>" (p i j x start stop w -> -> [xs Hxs]) "[-> Hx] Hw".
    iAssert ⌜cached cfg empty w ∧ consistent (graph w) ∧ heap_closed (heap w)⌝%I as %Hready.
    { iDestruct "Hw" as "[%Hcached Hw]". iDestruct "Hw" as (rs) "Hw".
      iDestruct (GraphList.sound with "Hw") as %(_ & Hok & Hclosed). done. }
    destruct Hready as (Hcached & Hok & Hclosed).
    iApply (GraphCopy.run_call cfg γ η δ ζ operation empty w (x,start,stop)
      (cmd w x xs start stop) (call x start stop) (λ _ _, loan x x)
      (GraphSlice.select cfg empty k w x xs start stop Hxs)
      (valid_command cfg empty k w x xs start stop Hok Hclosed Hcached Hxs)
      with "[Hx] Hw"); last by iFrame.
    apply (computed cfg empty base k w x xs start stop _ _ Hcached Hxs).
    by destruct (run_copy w (cmd w x xs start stop)).
  Qed.

  Lemma execute w x xs i j :
    contents table k w x = Some xs ->
    let reply := run_copy w (cmd w x xs i j) in
    loan x x -∗ active w None ==∗
    loan x x ∗ active reply.2 (pending reply.1) ∗ success_refs hold reply.1.
  Proof.
    intros Hxs reply. iIntros "Hx Hw".
    iAssert ⌜cached cfg empty w⌝%I as %Hcached. { iDestruct "Hw" as "[$ _]". }
    iPoseProof get_contract as "#Hget".
    iPoseProof ("Hget" $! x i j x i j w with "[//] [//] [] Hx Hw") as "H".
    { iPureIntro. by exists xs. }
    iMod (run_owned _ _ _ _ _ (GraphCopy.realize_raw cfg γ η δ ζ operation) with "H")
      as (out v) "[Href H]".
    iDestruct "H" as (after Hstep) "[Hx Hw]".
    apply (computed cfg empty base k w x xs i j _ _ Hcached Hxs) in Hstep.
    change ((out,after) = reply) in Hstep.
    destruct reply as [r last]. injection Hstep as -> ->.
    iModIntro. iFrame "Hx Hw". destruct r; last done.
    by iDestruct "Href" as (h _) "[_ $]".
  Qed.
End Slice.
