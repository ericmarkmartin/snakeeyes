From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed SequenceStorage Slices.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Items ListEdits ListPop
  RelativeIndex ReturnObject UpdateTrace NamedTrace PopLowering.
From SnakeEyes.Examples.ListPop Require Import Operation.

Section Graph.
  Context `{Countable Id}.
  Local Notation world := (sequence_state Id).
  Variable model : slice_model world Id Id.
  Variable release : Id -> option Id -> world -> world -> Prop.
  Variable fault : Id.
  Variable fail : bool.
  Variable x : Id.
  Variable w : world.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation array := (arrays model).
  Local Notation changed := (edit_state w x header (without_item items i)).

  (* Local obligations for the precise payload model. Deletion drops
     an edge while the client holds the selected item. Rollback drops
     the temporary while the list still holds the original edge.
     This profile requires those nonfinal drops to preserve the world. *)
  Record direct_list := {
    known_rows : published_row header ListPayload items x w ∧
      contents array ListPayload w x = Some items;
    missing_item : ∀ e after, index_failure array OutOfBounds w e after ->
      e = fault ∧ after = w;
    failed_delete : ∀ e after, resize_error model x w e after ->
      fail = true ∧ e = fault ∧ after = w;
    delete_commit : ∀ mid, committed array x w (without_item items i) mid -> mid = changed;
    release_edge : ∀ y after, at_index items i = Some y ->
      cleanup model (segment items i (i+1)) changed after -> after = changed;
    release_temporary : ∀ y after, at_index items i = Some y ->
      release y (Some fault) w after -> after = w
  }.

  Hypothesis direct : direct_list.
  Local Notation read := (read_at model x i).
  Local Notation remove := (remove_at model release x i).

  Lemma direct_read out after :
    read w out after -> item_action fault i x w out after.
  Proof.
    destruct (known_rows direct) as [Hrow Hcontents].
    intros (xs & Hxs & Hget). rewrite Hcontents in Hxs. injection Hxs as <-.
    apply (item_exact _ _ _ _ _ _ _ _ _ Hrow). rewrite /item_result.
    destruct Hget as [y Hy|e next Hnone Herr].
    - by rewrite Hy.
    - rewrite Hnone. by destruct (missing_item direct _ _ Herr) as [-> ->].
  Qed.

  Lemma direct_remove y mid :
    read w (Returned y) mid ->
    ∀ out after, remove y mid out after ->
      erase_action fault fail (cut_one i) x mid out after.
  Proof.
    destruct (known_rows direct) as [Hrow Hcontents].
    intros (xs & Hxs & Hget). rewrite Hcontents in Hxs. injection Hxs as <-.
    inversion Hget as [y' Hhit|]; subst mid.
    intros out after (stage & Hsplice & Hdrop).
    apply (erase_exact fault fail (cut_one i) x w header items _ _ Hrow).
    destruct Hsplice as [e last Hprep | ys ready e last Hprep Herr |
      ys ready zs installed last Hprep Hzs Hcommit Hcleanup].
    - destruct Hprep as [Hbad _]. discriminate.
    - destruct Hprep as [_ ->]. destruct (failed_delete direct _ _ Herr) as [Hfail [-> ->]].
      right. split; first done. split; first done. by apply (release_temporary direct y).
    - destruct Hprep as [[= ->] ->]. rewrite Hcontents in Hzs. injection Hzs as <-.
      have Hinstalled : installed = changed by apply (delete_commit direct).
      rewrite Hinstalled in Hcleanup. left. split; first done.
      rewrite Hdrop. by apply (release_edge direct y).
  Qed.

  Theorem pop_graph_trace limit out after :
    pop_effect model release x i w out after ->
    ∃ steps, update_run (relative_model limit fault fail) n n x w steps
      (result_status out) ((after,result_channel out),pending_error out).
  Proof.
    intros (steps & Htrace)%update_erase. exists steps.
    apply (proj2 (specialize_pop limit fault fail x w header items n (length items)
      (proj1 (known_rows direct)) (or_intror eq_refl) _ _ _)).
    apply trace_execution. eapply update_trace_incl; [apply direct_read|apply direct_remove|exact Htrace].
  Qed.
End Graph.
