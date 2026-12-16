From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphSlot GraphSigned.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership SequenceStorage
  GraphHandles GraphIndicator GraphRoots CountedGraph GraphReplies GraphCollection GraphList
  StorageRead Loan Realization RealizeEffects.

Section Native.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation hold := (root γ).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Implicit Types (w after : state) (k : array_kind) (x y : Id) (v : option Id)
    (h : sequence_header Id) (xs : list Id) (rs : gmultiset Id) (i : Z).

  Section Scalar.
    Context {A : Type}.
    Local Notation result := (api_result A Id).

    Definition scalar : binding Σ result result :=
      graph_reply γ δ (λ _, None).

    Lemma realize_scalar : realizable scalar.
    Proof. apply realize_graph_reply. Qed.

    Lemma run_scalar w rs out :
      (forall e, out = Raised e -> live (heap w) e) ->
      store w rs None -∗ run scalar out (λ r, ⌜r = out⌝ ∗ store w rs (pending r))%I.
    Proof.
      iIntros (Hlive) "Hw". destruct out as [a|e]; first by iFrame.
      iDestruct "Hw" as "[Hw Hr]".
      iPoseProof (install_error cfg γ η δ ζ rs w e (Hlive e eq_refl) with "Hw") as "H".
      iApply (run_wand (graph_raise γ δ) with "H"). iIntros (_) "Hw". by iFrame.
    Qed.

    Context {X : Type}.

    Definition refuse e : binding Σ X result :=
      reindex_binding scalar (λ _, Raised (report cfg e)).

    Lemma realize_refuse e : realizable (refuse e).
    Proof. apply realize_reindex, realize_scalar. Qed.

    Lemma run_refuse w rs a e :
      store w rs None -∗ run (refuse e) a (λ r,
        ⌜r = Raised (report cfg e)⌝ ∗ store w rs (pending r))%I.
    Proof.
      iIntros "Hw". iDestruct (sound with "Hw") as %(Hsafe & _).
      iApply (run_scalar w rs (Raised (report cfg e)) with "Hw").
      intros err [= <-]. by apply (fault_live _ _ Hsafe).
    Qed.
  End Scalar.

  Variable m : Z.
  Local Notation result := (api_result (length_value m) Id).

  Definition measure k : binding Σ Id result :=
    loan_binding (storage_read (λ w rs, store w rs None) (contents table k))
      (reindex_binding scalar (measured cfg m)).

  Lemma realize_measure k : realizable (measure k).
  Proof.
    apply realize_loan; first apply realize_storage_read.
    apply realize_reindex, realize_scalar.
  Qed.

  Lemma run_measure k w rs x xs :
    contents table k w x = Some xs ->
    store w rs None -∗ run (measure k) x (λ out,
      ⌜out = measured cfg m xs⌝ ∗ store w rs (pending out))%I.
  Proof.
    iIntros (Hxs) "Hw". iApply (run_storage_read (λ w rs, store w rs None)
      (contents table k) w rs _ _ _ Hxs with "Hw"). iIntros "Hw".
    iDestruct (sound with "Hw") as %(Hsafe & _).
    iApply (run_scalar w rs (measured cfg m xs) with "Hw").
    intros e. rewrite /measured. destruct (checked_count m xs); first discriminate.
    intros [= <-]. by apply (fault_live _ _ Hsafe).
  Qed.
End Native.
