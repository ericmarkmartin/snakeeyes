From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Slices SequenceStorage
  GraphTuple RootDrain GraphCollection GraphCollectionAPI GraphIndex GraphList GraphSlot.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Ownership RootList
  SequenceStorage GraphHandles CountedGraph GraphList GraphIndex GraphSplice GraphListRelease
  Realization.

Section Native.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation hold := (root γ).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation acquired := (with_return (@Some Id)).
  Local Notation error := (index_id reserve).
  Local Notation optional := (accepted_ref hold).
  Local Notation args := (Id * option Id * Z)%type.
  Local Notation status := (api_result unit Id).
  Implicit Types (w after : state) (k : array_kind) (x y : Id) (v : option Id)
    (h : sequence_header Id) (xs : list Id) (rs : gmultiset Id) (i : Z).

  Local Notation get k := (GraphIndex.strong cfg reserve γ η δ ζ k).

  Definition fetch k : binding Σ (Id * Z) (api_result Id Id).
  Proof.
    refine {| run := λ a Φ, run (get k) a (λ v, Φ (tuple_answer error v)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (v) "H". by iApply "Hk".
  Defined.

  Lemma realize_fetch k : realizable (fetch k).
  Proof.
    iIntros (a Φ) "H". iMod (realize_strong cfg reserve γ η δ ζ k a _ with "H") as (v) "H".
    by iExists (tuple_answer error v).
  Qed.

  Lemma run_fetch k w rs x xs i :
    contents table k w x = Some xs ->
    store w rs None -∗ run (fetch k) (x,i) (λ out,
      ⌜array_read table xs w i out w⌝ ∗ store w (acquired rs out) (pending out) ∗
        success_refs hold out)%I.
  Proof.
    iIntros (Hxs) "[Hw Hd]".
    iPoseProof (counted_read cfg reserve γ η δ ζ k w rs x xs i Hxs with "Hw") as "H".
    iApply (run_wand (get k) with "H"). iIntros (v) "[Hv Hw]".
    iDestruct (reference_exact with "Hv") as "[-> Hv]".
    iSplit; first by iPureIntro; apply (read_exact cfg reserve).
    iFrame "Hw Hd". by destruct (at_index xs i).
  Qed.

  Definition installed w x h xs i v :=
    match at_index xs i with Some _ => edit w x h (changed xs i v) | None => w end.

  (* The input value remains the caller's. Only the selected old
     occurrence is owned temporarily, and no root moves on a miss. *)
  Definition transfer : binding Σ args (option Id).
  Proof.
    refine {| run := λ a Φ, (∃ w rs h xs,
      let old := at_index xs a.2 in
      let mid := installed w a.1.1 h xs a.2 a.1.2 in
      ⌜row w a.1.1 h xs⌝ ∗ ⌜items_live (graph w) (replacement a.1.2)⌝ ∗
      store w rs None ∗
      (store mid (with_indicator rs old) None -∗ optional old -∗ Φ old))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs Hrow Hlive) "[Hw H]".
    iExists w,rs,h,xs. iFrame. do 2 (iSplit; first done).
    iIntros "Hw Hy". iApply "Hk". by iApply ("H" with "Hw Hy").
  Defined.

  Lemma realize_transfer : realizable transfer.
  Proof.
    iIntros ([[x v] i] Φ) "H". iDestruct "H" as (w rs h xs Hrow Hlive) "[Hw Hk]".
    cbn [fst snd] in Hrow,Hlive.
    iEval (cbn [fst snd]) in "Hk". iEval (rewrite /installed) in "Hk".
    destruct (at_index xs i) as [old|] eqn:Hi.
    - iMod (GraphSplice.change cfg γ η δ ζ w rs x h xs i (i+1)
        (replacement v) Hrow Hlive with "Hw") as "[Hw Hr]".
      iEval (rewrite (retired_one _ _ _ Hi) /= pin_cons pin_empty) in "Hw".
      iEval (rewrite (retired_one _ _ _ Hi) /= list_roots_cons) in "Hr".
      iDestruct "Hr" as "[Hr _]". iModIntro. iExists (Some old).
      by iApply ("Hk" with "Hw Hr").
    - iModIntro. iExists None. by iApply ("Hk" with "Hw []").
  Qed.

  Variable drop : binding Σ Id unit.
  Local Notation fail := (GraphListRelease.finish cfg γ δ reserve).

  Definition change : binding Σ args status.
  Proof.
    refine {| run := λ a Φ, run transfer a (λ old,
      match old with
      | Some y => run drop y (λ _, Φ (Returned tt))
      | None => run fail false Φ
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand transfer with "H"). iIntros ([y|]) "H".
    - iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
    - by iApply (run_wand fail with "H Hk").
  Defined.

  Lemma realize_change : realizable drop -> realizable change.
  Proof.
    iIntros (Hdrop a Φ) "H". iMod (realize_transfer a _ with "H") as ([y|]) "H".
    - iMod (Hdrop y _ with "H") as (_) "H". by iExists (Returned tt).
    - by iApply (realize_finish cfg γ δ reserve false).
  Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Lemma live_input w rs v :
    store w rs None -∗ optional v -∗ ⌜items_live (graph w) (replacement v)⌝.
  Proof.
    iIntros "[(_ & _ & [Hs _] & _) _] Hv". destruct v as [y|]; last first.
    { iPureIntro. intros z Hz. set_solver. }
    iDestruct (sequence_root_live with "Hs Hv") as %Hy.
    iPureIntro. intros z Hz. by have -> : z = y by set_solver.
  Qed.

  Lemma run_change w rs x h xs i v :
    row w x h xs ->
    drops cfg γ η δ ζ R drop -∗ optional v -∗ store w rs None -∗
    run change (x,v,i) (λ out, ∃ after,
      ⌜update cfg reserve w x h xs i v out after /\
        match at_index xs i with
        | Some old => R rs old (installed w x h xs i v) after
        | None => True
        end⌝ ∗ optional v ∗ store after rs (pending out))%I.
  Proof.
    iIntros (Hrow) "#Hdrop Hv Hw".
    iDestruct (live_input with "Hw Hv") as %Hlive.
    iExists w,rs,h,xs. iFrame "Hw". do 2 (iSplit; first done).
    cbn [fst snd]. rewrite /update /installed. destruct (at_index xs i) as [old|].
    - iIntros "Hw Hr". iApply (run_wand drop with "(Hdrop Hw Hr)").
      iIntros (_) "H". iDestruct "H" as (after [Hrelease HR]) "Hw".
      iExists after. by iFrame.
    - iIntros "Hw _".
      iPoseProof (run_finish cfg γ η δ ζ reserve w rs false with "Hw") as "H".
      iApply (run_wand fail with "H"). iIntros (out) "[-> Hw]". iExists w. by iFrame.
  Qed.
End Native.
