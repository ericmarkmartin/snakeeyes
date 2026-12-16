From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphSlot GraphSigned.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership SequenceStorage
  GraphHandles GraphIndicator GraphRoots CountedGraph GraphReplies GraphCollection GraphList
  StorageRead Loan Realization RealizeEffects Methods ItemCalls IndexDispatch
  RealizeIndex GraphListRelease SequenceAccess ObjectCall Publication
  GraphAdjust GraphRoutes RealizePublication.

(* Only the current exact list and tuple slots are fixed. A fallback
   may invoke Python, and can change the store on either exit. *)
Record callbacks (Σ : gFunctors) (Id : Type) (m : Z) := {
  call_length : binding Σ Id (api_result (length_value m) Id);
  call_read : binding Σ (Id * Z) (api_result Id Id);
  call_write : binding Σ (Id * option Id * Z) (api_result unit Id);
  missing_read : binding Σ (Id * Z) (api_result Id Id);
  missing_write : binding Σ (Id * option Id * Z) (api_result unit Id)
}.

Arguments call_length {_ _ _} _.
Arguments call_read {_ _ _} _.
Arguments call_write {_ _ _} _.
Arguments missing_read {_ _ _} _.
Arguments missing_write {_ _ _} _.

Section Signed.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Variable base : sequence_model (queue_state Id) Id Id m.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation hold := (root γ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation model := (GraphSigned.model cfg reserve m base).
  Local Notation receiver := (logical_handle hold).
  Local Notation same := (@eq (option Id)).
  Local Notation pair := (Id * option Id)%type.
  Local Notation read := (λ _ : Id, Fetch).
  Local Notation write := (λ a : pair, writing_slot a.2).
  Local Notation invoke := (λ a : pair, write_item model a.2 a.1).

  Variable custom : callbacks Σ Id m.
  Local Notation count := (adjust cfg m γ η δ ζ (call_length custom)).
  Local Notation fetch := (reads cfg reserve γ η δ ζ (call_read custom)).
  Local Notation no_read := (missing cfg γ η δ ζ id (missing_read custom)).
  Local Notation no_write := (missing cfg γ η δ ζ fst (missing_write custom)).

  Definition length_spec := adjust_length_spec base active hold id (call_length custom).
  Definition read_spec : iProp Σ :=
    (length_spec ∗ custom_read cfg m base γ η δ ζ (call_read custom) ∗
      fallback_fail cfg m base γ η δ ζ hold hold id read (missing_read custom))%I.
  Definition write_spec : iProp Σ :=
    (length_spec ∗ custom_write cfg m base γ η δ ζ (call_write custom) ∗
      fallback_fail cfg m base γ η δ ζ (writing hold) no_loan fst write (missing_write custom))%I.

  (* Realization is separate from the API contracts, since a user
     callback may diverge under a partial correctness interpretation. *)
  Definition reads_terminate :=
    realizable (call_length custom) /\ realizable (call_read custom) /\
      realizable (missing_read custom).
  Definition writes_terminate :=
    realizable (call_length custom) /\ realizable (call_write custom) /\
      realizable (missing_write custom).

  Definition read_worker := dispatch model active read id no_read fetch count.
  Definition get := publish_binding read_worker publish_logical.

  Lemma realize_worker : reads_terminate -> realizable read_worker.
  Proof.
    intros (Hlen & Hread & Hmiss).
    exact (realize_dispatch model active read id no_read fetch count
      (realize_missing cfg γ η δ ζ id _ Hmiss) (realize_reads cfg reserve γ η δ ζ _ Hread)
      (GraphAdjust.realize_adjust cfg m γ η δ ζ _ Hlen)).
  Qed.

  Lemma realize_get : reads_terminate -> realizable get.
  Proof.
    intros Hcustom. exact (realize_publication read_worker publish_logical
      (realize_worker Hcustom) realize_logical).
  Qed.

  Lemma read_contract :
    read_spec -∗ item_call_spec active hold no_loan hold
      (λ x i w, sequence_read model x w i) read_worker.
  Proof.
    iIntros "(Hlength & Hread & Hmiss)".
    iApply (implement_sequence_read model active hold read_worker).
    iApply (RealizeIndex.implementation model active hold hold read id (read_item model)
      no_read fetch count with "[Hmiss] [Hlength] [Hread]").
    - by iApply (missing_contract cfg reserve m base γ η δ ζ hold hold id read
        (read_item model) _ with "Hmiss").
    - by iApply (adjust_contract cfg reserve m base γ η δ ζ _ with "Hlength").
    - by iApply (GraphRoutes.read_contract cfg reserve m base γ η δ ζ _ with "Hread").
  Qed.

  Lemma get_contract :
    read_spec -∗ Iris.Sequence.get_spec active receiver (@eq Z) model
      (owned_binding same receiver get).
  Proof.
    iIntros "H". iApply (publish_fetch model active hold same receiver
      read_worker publish_logical with "[H] []").
    - by iApply (read_contract with "H").
    - iApply logical_publication.
  Qed.

  Variable drop : binding Σ Id unit.
  Local Notation change := (writes cfg reserve γ η δ ζ drop (call_write custom)).
  Local Notation adjust_pair := (reindex_binding count (@fst Id (option Id))).
  Local Notation assigned := (λ a : Id * Z * Id, ((a.1.1,Some a.2),a.1.2)).
  Local Notation deleted := (λ a : Id * Z, ((a.1,None),a.2)).

  Definition write_worker := dispatch model active write fst no_write change adjust_pair.
  Definition set := reindex_binding write_worker assigned.
  Definition delete := reindex_binding write_worker deleted.

  Lemma realize_update :
    writes_terminate -> realizable drop -> realizable write_worker.
  Proof.
    intros (Hlen & Hwrite & Hmiss) Hdrop.
    exact (realize_dispatch model active write fst no_write change adjust_pair
      (realize_missing cfg γ η δ ζ fst _ Hmiss)
      (realize_writes cfg reserve γ η δ ζ drop _ Hdrop Hwrite)
      (realize_reindex count fst (GraphAdjust.realize_adjust cfg m γ η δ ζ _ Hlen))).
  Qed.

  Lemma realize_set :
    writes_terminate -> realizable drop -> realizable set.
  Proof. intros Hw Hd. exact (realize_reindex write_worker assigned (realize_update Hw Hd)). Qed.

  Lemma realize_delete :
    writes_terminate -> realizable drop -> realizable delete.
  Proof. intros Hw Hd. exact (realize_reindex write_worker deleted (realize_update Hw Hd)). Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Lemma write_contract :
    write_spec -∗ drops cfg γ η δ ζ R drop -∗
    item_call_spec active (writing hold) no_loan no_loan
      (λ a i w, sequence_write model a.2 a.1 w i) write_worker.
  Proof.
    iIntros "(Hlength & Hwrite & Hmiss) Hdrop".
    iApply (implement_sequence_write model active hold write_worker).
    iApply (RealizeIndex.implementation model active (writing hold) no_loan write fst
      invoke no_write change adjust_pair with "[Hmiss] [Hlength] [Hwrite Hdrop]").
    - by iApply (missing_contract cfg reserve m base γ η δ ζ (writing hold) no_loan
        fst write invoke _ with "Hmiss").
    - by iApply (adjust_writing cfg reserve m base γ η δ ζ _ with "Hlength").
    - by iApply (GraphRoutes.write_contract cfg reserve m base γ η δ ζ drop R _
        with "Hdrop Hwrite").
  Qed.

  Lemma set_contract :
    write_spec -∗ drops cfg γ η δ ζ R drop -∗
    Iris.Sequence.set_spec active receiver (@eq Z) model set.
  Proof.
    iIntros "Hw Hd". iPoseProof (write_contract with "Hw Hd") as "H".
    by iApply (publish_set model active hold write_worker with "H").
  Qed.

  Lemma delete_contract :
    write_spec -∗ drops cfg γ η δ ζ R drop -∗
    Iris.Sequence.delete_spec active receiver (@eq Z) model delete.
  Proof.
    iIntros "Hw Hd". iPoseProof (write_contract with "Hw Hd") as "H".
    by iApply (publish_delete model active hold write_worker with "H").
  Qed.
End Signed.
