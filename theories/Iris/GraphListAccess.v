From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Mutation
  SequenceStorage SequenceProducts HintExample ArrayDrainExample ArraySchedule GraphCollection
  GraphCollectionAPI SnapshotRetirement GraphList.
From SnakeEyes.Iris Require Import Contract Effects Ownership SequenceStorage QueueSchedule
  Reference Methods GraphHandles GraphIndicator GraphRoots CountedGraph GraphCollection
  GraphCollectionDrop GraphReclaim.

From SnakeEyes.Runtime Require Import Collections SequenceIterator Remainder GraphIndex.
From SnakeEyes.Iris Require Import ObjectCall OptionalObject Publication CollectionCall Collections
  Array Realization GraphCollectionAPI GraphIndex GraphList.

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
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation same := (@eq (option Id)).
  Local Notation valid := (λ w : state, live (heap w)).
  Local Notation address := (λ _ : state, @id Id).
  Local Notation source := (GraphCollectionAPI.receiver cfg γ).
  Local Notation src := (source_id cfg).

  Lemma framed w err :
    active w err ⊣⊢ GraphCollectionAPI.runtime cfg γ η δ ζ w err ∗ rows γ η (graph w).
  Proof.
    iSplit.
    - iDestruct 1 as (rs) "[Hw $]". by iExists rs.
    - iIntros "[Hw Hr]". iDestruct "Hw" as (rs) "Hw". iExists rs. by iFrame.
  Qed.

  (* The first implementation gave the shape to the caller. Here the
     collector uses the same logical worker and folds the fresh row
     into the table before exposing the result. *)
  Lemma collect_contract base f n k :
    ⊢ collect_spec (GraphCollectionAPI.model cfg base f n) active source (sequence_op k)
       (entry cfg γ η δ ζ f n k).
  Proof.
    iIntros "!>" (p x w _) "[[-> Hx] ->] Hw".
    iDestruct "Hw" as (rs) "Hw".
    iDestruct (sound with "Hw") as %(Hsafe & Hok & _).
    iDestruct "Hw" as "[Hw Hrows]".
    iApply (publish_run active hold same loan (worker cfg γ η δ ζ f n k) publish_logical
      src (collect_call (GraphCollectionAPI.model cfg base f n) (sequence_op k) src) w
      (λ _ _, source src src) with "[]"); first iApply logical_publication.
    iExists w,rs. iFrame "Hx Hw". iSplit; first done.
    iIntros "Hx Hw Hr Hd". iExists (convert cfg f n k w).2.
    iSplit; first by iPureIntro; apply (conversion cfg base f n k w Hsafe).
    iFrame "Hr". iSplitL "Hx"; first by iFrame.
    iExists _. iFrame "Hw".
    by iApply (store_receipt cfg γ η w f n k Hsafe Hok with "Hrows Hd").
  Qed.

  Lemma read_frame (reserve : index_reserve cfg) k strong get :
    read_spec table (GraphCollectionAPI.runtime cfg γ η δ ζ)
      loan loan (@eq Z) same valid address k strong get -∗
    read_spec table active loan loan (@eq Z) same valid address k strong get.
  Proof.
    iIntros "#Hapi !>" (p i xs x w n Hi Hrow) "Hx Hw".
    iEval (rewrite framed) in "Hw". iDestruct "Hw" as "[Hw Hr]".
    iPoseProof ("Hapi" $! p i xs x w n with "[//] [//] Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hstep) "[Hresult Hw]".
    have [_ Heq] := proj1 (read_exact cfg reserve xs w n out last) Hstep. subst last.
    iExists out,w. rewrite framed. by iFrame.
  Qed.

  Lemma borrowed_contract (reserve : index_reserve cfg) k :
    ⊢ read_spec table active loan loan (@eq Z) same valid address k false
      (borrow cfg reserve γ η δ ζ k).
  Proof. iApply (read_frame reserve). iApply GraphIndex.borrowed_contract. Qed.

  Lemma strong_contract (reserve : index_reserve cfg) k :
    ⊢ read_spec table active loan loan (@eq Z) same valid address k true
      (strong cfg reserve γ η δ ζ k).
  Proof. iApply (read_frame reserve). iApply GraphIndex.strong_contract. Qed.

  Lemma promote_contract :
    ⊢ promote_spec active same loan valid address (graph_pin γ).
  Proof.
    iPoseProof (GraphIndex.promote_contract cfg γ η δ ζ) as "#Hpin".
    iIntros "!>" (v obj w err Hv) "Hw". iEval (rewrite framed) in "Hw".
    iDestruct "Hw" as "[Hw Hr]".
    iPoseProof ("Hpin" $! v obj w err with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[$ Hw]". rewrite framed. by iFrame.
  Qed.

  Lemma release_contract :
    ⊢ release_spec active same loan Remainder.inert (graph_drop γ).
  Proof.
    iPoseProof (GraphCollectionDrop.implementation cfg γ η δ ζ) as "#Hdrop".
    iIntros "!>" (v obj w err) "Hx Hw". iEval (rewrite framed) in "Hw".
    iDestruct "Hw" as "[Hw Hr]".
    iPoseProof ("Hdrop" $! v obj w err with "Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H". iDestruct "H" as (last Hlast) "Hw".
    have Heq : last = w by destruct obj. subst last.
    iExists w. rewrite framed. by iFrame.
  Qed.

  (* The retained token has the exact logical address of the original
     handle. A null input has no such address in this profile. *)
  Definition argument p obj :=
    match obj with Some x => loan p x | None => False%I end.
  Definition retained_handle obj p := graph_reference γ obj (Some p).

  Definition retain : binding Σ Id unit.
  Proof.
    refine {| run := λ p Φ, run (graph_pin γ) (Some p) (λ _, Φ tt) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_retain : realizable retain.
  Proof.
    iIntros (p Φ) "H". iMod (realize_pin γ _ _ with "H") as (_) "H". by iExists tt.
  Qed.

  Lemma retain_contract : ⊢ retain_spec active argument retained_handle retain.
  Proof.
    iPoseProof promote_contract as "#Hpin".
    iIntros "!>" (p [x|] w err) "Hx Hw"; last done.
    iDestruct "Hx" as "[-> Hx]".
    iAssert ⌜live (heap w) x⌝%I as %Hx.
    { iDestruct "Hw" as (rs) "[(_ & _ & [Hs _] & _) _]".
      by iApply (sequence_root_live with "Hs Hx"). }
    iPoseProof ("Hpin" $! (Some x) (Some x) w err with "[] Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (r) "[Hr $]".
    iDestruct (reference_exact with "Hr") as "[-> Hr]".
    iSplitL "Hx"; first by iFrame. rewrite /retained_handle reference_exact. by iFrame.
  Qed.
End Lists.
