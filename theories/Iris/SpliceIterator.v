From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Slices SequenceStorage
  GraphCollection GraphList GraphListEdit GraphSplice SplicePreparation SpliceIterator.
From SnakeEyes.Iris Require Import Contract Ownership Realization GraphList GraphListEdit
  SplicePreparation.

Section Iterable.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation entries := (api_result (list Id) Id).
  Local Notation source := (binding Σ (Id * Id) entries).
  Variable fail_after : bool.
  Local Notation accepted w x xs := (admit_size (edits space) w x (S (length xs))).
  Local Notation reply := (answer cfg space fail_after).
  Local Notation mid := (next cfg space).
  Local Notation src := (source_id cfg).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id)
    (h : sequence_header Id) (xs : list Id).

  Lemma append_first w rs x h xs y :
    row w x h xs ->
    store w rs None -∗ hold y ==∗
    store (mid w x h xs y) rs (pending (reply w x xs y)) ∗ hold y.
  Proof.
    iIntros (Hrow) "Hw Hy".
    iMod (update cfg γ η δ ζ (edits space) w rs x h xs (Insert None y)
      Hrow with "Hw Hy") as "[Hw $]".
    iEval (rewrite append_result) in "Hw". rewrite /next /answer.
    destruct (accepted w x xs); last done. destruct fail_after; last done.
    iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %[Hsafe _].
    iApply (GraphList.fail cfg γ η δ ζ _ _ _ (memory_live _ _ Hsafe) with "Hw").
  Qed.

  Definition iterate : source.
  Proof.
    refine {| run := λ a Φ, (∃ w rs h xs,
      ⌜row w a.1 h xs⌝ ∗ store w rs None ∗ hold a.2 ∗
      (store (mid w a.1 h xs a.2) rs (pending (reply w a.1 xs a.2)) -∗
        hold a.2 -∗ Φ (reply w a.1 xs a.2)))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs h xs Hrow) "(Hw & Hy & H)".
    iExists w,rs,h,xs. iFrame. iSplit; first done.
    iIntros "Hw Hy". iApply "Hk". by iApply ("H" with "Hw Hy").
  Defined.

  Lemma realize_iterate : realizable iterate.
  Proof.
    iIntros ([x y] Φ) "H". iDestruct "H" as (w rs h xs Hrow) "(Hw & Hy & H)".
    iMod (append_first w rs x h xs y Hrow with "Hw Hy") as "[Hw Hy]".
    iModIntro. iExists (reply w x xs y). by iApply ("H" with "Hw Hy").
  Qed.

  Definition prepare := convert cfg space γ η δ ζ iterate.

  Lemma realize_prepare : realizable prepare.
  Proof. apply realize_convert, realize_iterate. Qed.

  Variable base : slice_model state Id Id.
  Local Notation scripted := (script cfg space fail_after base).

  Lemma iteration_contract :
    ⊢ iter_spec cfg γ η δ ζ scripted (domain cfg) iterate.
  Proof.
    iIntros "!>" (w rs x h xs y Hallow Hrow Hne Hopaque) "Hx Hy Hw".
    have Hy : y = src.
    { destruct Hallow as [Heq|[Heq|Heq]]; first discriminate.
      - by injection Heq as <-.
      - by injection Heq. }
    subst y. iExists w,rs,h,xs. iFrame "Hw Hy". iSplit; first done.
    iIntros "Hw Hy".
    iAssert ⌜live (heap (mid w x h xs src)) src⌝%I as %Hlive.
    { iDestruct (GraphList.sound cfg γ η δ ζ _ _ _ with "Hw") as %[Hsafe _].
      iPureIntro. exact (source_live cfg _ Hsafe). }
    iExists (mid w x h xs src). iFrame "Hx Hy Hw". iPureIntro. split.
    - change ((if bool_decide (src = src) then iteration cfg space fail_after x src
        else Slices.prepare base x src) w (reply w x xs src) (mid w x h xs src)).
      rewrite bool_decide_true //. by exists h,xs.
    - cbn [fst snd]. rewrite /answer. destruct (accepted w x xs && negb fail_after); last done.
      split.
      + intros z Hz. rewrite elem_of_cons elem_of_nil in Hz. by destruct Hz as [->|[]].
      + exists h,(updated cfg space w x xs src). by apply after_row.
  Qed.

  Lemma prepare_contract :
    ⊢ spec cfg space γ η δ ζ scripted (domain cfg) prepare.
  Proof. iApply implementation. iApply iteration_contract. Qed.
End Iterable.
