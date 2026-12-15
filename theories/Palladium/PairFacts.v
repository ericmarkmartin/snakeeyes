From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Scope Analysis Infer AbstractCalls Identity IdentityFacts PairAnalysis.
From Stdlib Require Import Bool ZArith Lia.

Lemma path_coverage normal failure yes no r :
  join_paths normal failure yes no = Some r ->
  (normal = true -> ∃ a, yes = Some a ∧ included a r) ∧
  (failure = true -> ∃ b, no = Some b ∧ included b r).
Proof.
  destruct normal, failure; simpl.
  - destruct yes as [a|], no as [b|]; try discriminate. intros [= <-].
    split; intros _; [exists a|exists b]; split; try done; apply covered_by_join.
  - intros ->. split; last done. intros _. exists r. split; first done. by split.
  - intros ->. split; first done. intros _. exists r. split; first done. by split.
  - discriminate.
Qed.

Lemma selected_branch s h same yes no r :
  reachable_test s same h = true -> join_test s h yes no = Some r ->
  ∃ a, (if same then yes else no) = Some a ∧ included a r.
Proof.
  intros Htest Hpaths. destruct (path_coverage _ _ _ _ _ Hpaths) as [Hyes Hno].
  destruct same; [by apply Hyes|by apply Hno].
Qed.

Section Bounds.
  Context {Id : Type}.
  Implicit Types (items : list Id).

  Lemma read_succeeds items info n y next r :
    predicts_count items (stored_count info) -> at_index items n = Some y ->
    read_report info n next = Some r ->
    ∃ a, next = Some a ∧ included a r.
  Proof.
    rewrite /read_report /classify_read /at_index.
    destruct (Z.ltb n 0); first discriminate.
    destruct (stored_count info) as [d|].
    - intros Hlen Hhit. simpl in Hlen. subst d.
      have Hin : (Z.to_nat n < length items)%nat by apply List.nth_error_Some; congruence.
      rewrite (proj2 (Nat.ltb_lt _ _) Hin). intros ->. exists r. split; first done. by split.
    - intros _ _. destruct next as [a|]; last discriminate. intros [= <-].
      exists a. split; [done|apply added_error].
  Qed.

  Lemma read_fails items info n next r :
    predicts_count items (stored_count info) -> at_index items n = None ->
    read_report info n next = Some r -> exceptional r = true.
  Proof.
    rewrite /read_report /classify_read /at_index.
    destruct (Z.ltb n 0); first by intros _ _ [= <-].
    destruct (stored_count info) as [d|].
    - intros Hlen Hmiss. simpl in Hlen. subst d. apply List.nth_error_None in Hmiss.
      rewrite (proj2 (Nat.ltb_ge _ _) Hmiss). by intros [= <-].
    - intros _ _. destruct next; last discriminate. by intros [= <-].
  Qed.
End Bounds.

Section Facts.
  Context `{Countable Id}.
  Implicit Types (receivers : duo Id) (headers : duo (sequence_header Id))
    (rows : duo (list Id)) (info : duo facts) (profile : pair_profile).

  Definition classes_match headers profile :=
    shared_class profile = true <->
      sequence_class headers.1 = sequence_class headers.2.

  Lemma classes_side headers profile s :
    classes_match headers profile ->
    (shared_class profile = true <->
      sequence_class (pick headers s) = sequence_class (pick headers (other s))).
  Proof.
    intros Hsame. destruct s; first done. rewrite /classes_match in Hsame.
    rewrite Hsame. split; by intros Heq; symmetry.
  Qed.

  Definition counts_match rows info :=
    ∀ s, predicts_count (pick rows s) (stored_count (pick info s)).

  Definition rows_step receivers f s rows :=
    change_one s (next_items f (pick receivers s) (pick rows s)) rows.

  Lemma pair_counts receivers mode profile f s rows info :
    counts_match rows info -> counts_match (rows_step receivers f s rows)
      (pair_effect mode profile f s info).
  Proof.
    intros Hcounts k. destruct (decide (k = s)) as [->|Hdiff].
    - rewrite /rows_step /change_one /pair_effect !pick_focus /=.
      apply update_count. by apply Hcounts.
    - have -> : k = other s by destruct k, s; done.
      rewrite /rows_step /change_one /pair_effect !pick_other /=. by apply Hcounts.
  Qed.

  (* The untouched object keeps its own payload. Whether its slot
     changes is determined by class identity, independently of which
     object was passed to the callback. *)
  Lemma neighboring_slot (fault x : Id) (w after : sequence_state Id)
      header family items cls mode f shared before :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    (shared = true <-> sequence_class header = cls) ->
    slot_evidence w cls (known_slot before) ->
    hook_action fault f x w (Returned tt) after ->
    slot_evidence after cls (known_slot (other_facts mode f shared before)).
  Proof.
    intros Hvalid Hrow Hclass Hslot. destruct f; simpl.
    - by intros [_ ->].
    - intros [_ ->].
      destruct (class_from_payload _ _ _ _ _ Hvalid Hrow) as (d & Hd & Hcls).
      rewrite /install_slot Hd Hcls. destruct shared.
      + have <- := proj1 Hclass eq_refl.
        destruct mode; first by rewrite /slot_evidence /= lookup_insert_eq. done.
      + have Hne : sequence_class header ≠ cls by intuition congruence.
        destruct (known_slot before); last done.
        by rewrite /slot_evidence /= lookup_insert_ne.
    - done.
    - by intros (h & ys & _ & _ & ->).
    - by intros [Hbad _].
    - by intros (h & ys & _ & _ & ->).
    - by intros [_ [_ ->]].
    - by intros [_ ->].
    - by intros (h & ys & _ & [[_ ->]|[Hbad _]]).
  Qed.
End Facts.
