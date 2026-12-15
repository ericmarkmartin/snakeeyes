From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects Indexed Slices SequenceStorage
  GraphCollection GraphCollectionExample GraphCollectionAPI GraphList GraphSplice
  SplicePreparation SpliceExecution SpliceIterator ListFinalizer.
From SnakeEyes.Iris Require Import Ownership OperatorPhase Realization GraphList GraphListClient
  ListFinalizer ListFinalizerExample Slices SplicePreparation SpliceExecution SpliceIterator
  SpliceClient.
Import ListNotations.

(* Reuse the watched five from ListFinalizerExample. The source at
   four can also act as a generator that appends itself before yielding
   or raising. Eight is the receiving list. *)
Definition budget copy save : splice_capacity watch :=
  {| edits := watch_profile; can_copy := λ _ _ _, copy; can_save := λ _ _ _, save |}.
Definition room := budget true true.
Definition tight := budget false false.

Definition run_drop rs x w := ListFinalizer.result 5 8 watch watch_profile w rs x.
Definition run_list b rs xs i j chosen w :=
  evaluate watch b run_drop rs 8 hdr xs i j chosen w.
Definition appended := edit before 8 hdr [5;7;4].
Definition repeated := edit appended 8 hdr [4;4;4].
Definition snapshot := edit before 8 hdr [5;7;7].
Definition duplicates := make [5;5;7].
Definition removed := edit duplicates 8 hdr [7].
Definition observed := edit removed 8 hdr [7;7].
Definition large := make (repeat 4 10).

Lemma self_copy :
  run_list room (handles ⊎ {[+ 8 +]}) initial_items 0 1 (Returned initial_items) before =
    (Returned tt,snapshot).
Proof. vm_compute. reflexivity. Qed.

Lemma copy_fails :
  fast watch tight before 8 initial_items (Some 8) = Some (Raised 7).
Proof. done. Qed.

Lemma long_save :
  run_list tight handles (repeat 4 10) 0 9 (Returned []) large = (Raised 7,large).
Proof. vm_compute. reflexivity. Qed.

Lemma full_clear :
  run_list tight handles (repeat 4 10) (-100) 100 (Returned []) large =
    (Returned tt,edit large 8 hdr []).
Proof. vm_compute. reflexivity. Qed.

Lemma reverse_order :
  install watch room appended 8 hdr [5;7;4] 0 2 [4] =
    (Returned [7;5],edit appended 8 hdr [4;4]).
Proof. vm_compute. reflexivity. Qed.

Lemma both_callbacks :
  run_list room handles [5;7;4] 0 2 (Returned [4]) appended = (Returned tt,repeated).
Proof. vm_compute. reflexivity. Qed.

Lemma reclip :
  run_list room handles [5;7;4] 2 3 (Returned [4]) appended = (Returned tt,appended).
Proof. vm_compute. reflexivity. Qed.

Lemma only_last :
  run_list room handles [5;5;7] 0 2 (Returned []) duplicates = (Returned tt,observed).
Proof. vm_compute. reflexivity. Qed.

Lemma repeated_live : items_live (graph (start [5;5;7] [8;9])) [5;5;7].
Proof.
  intros x Hx. rewrite !elem_of_cons elem_of_nil in Hx.
  destruct Hx as [->|[->|[->|[]]]]; apply check_live_exact; done.
Qed.

Section Examples.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Variable base : slice_model (queue_state nat) nat nat.
  Local Notation scripted b fail := (script watch b fail base).
  Local Notation m b fail := (GraphSplice.model watch b (scripted b fail)).
  Local Notation state := (managed watch).
  Local Notation read b γ η δ ζ fail := (SpliceIterator.prepare watch b γ η δ ζ fail).
  Local Notation drop γ η δ ζ := (finalizer watch γ η δ ζ watch_profile 5 8).
  Local Notation set b γ η δ ζ fail :=
    (setter watch b γ η δ ζ (read b γ η δ ζ fail) (drop γ η δ ζ)).
  Local Notation fact γ := (object_fact γ 5 1 observed_record).

  Lemma can_run b γ η δ ζ fail : realizable (set b γ η δ ζ fail).
  Proof.
    apply realize_setter; [apply realize_prepare|apply realize_finalizer].
  Qed.

  Lemma api b γ η δ ζ fail :
    ⊢ set_spec (m b fail) (runtime watch γ η δ ζ)
      (receiver γ (λ x, x = 8)) (argument γ (domain watch 8)) (@eq Z) true
      (set b γ η δ ζ fail).
  Proof.
    iApply (set_contract watch b γ η δ ζ _ _ _ (transition run_drop) (domain watch)
      with "[] []").
    - by intros x input ->.
    - iApply prepare_contract.
    - iApply (finalizer_contract watch γ η δ ζ watch_profile 5 8 permits).
  Qed.

  Lemma run_known b γ η δ ζ fail w rs xs i j input selected mid current :
    domain watch 8 input -> row w 8 hdr xs ->
    prediction watch b (scripted b fail) w 8 input selected mid -> row mid 8 hdr current ->
    let r := run_list b rs current i j selected mid in
    root γ 8 -∗ accepted_ref (root γ) input -∗ state γ η δ ζ w rs None ==∗
    root γ 8 ∗ accepted_ref (root γ) input ∗ state γ η δ ζ r.2 rs (pending r.1) ∗
      ⌜list_splice (m b fail) 8 i j input w r.1 r.2⌝.
  Proof.
    iIntros (Hallow Hrow Hpredict Hcur r) "Hx Hy Hw".
    iApply (SpliceExecution.execute watch b γ η δ ζ (read b γ η δ ζ fail)
      (drop γ η δ ζ) _ (domain watch) run_drop w rs 8 hdr xs i j input selected mid hdr current
      (realize_prepare _ _ _ _ _ _ _) (realize_finalizer _ _ _ _ _ _ _ _)
      Hallow Hrow Hpredict Hcur with "[] [] Hx Hy Hw").
    - iApply prepare_contract.
    - iApply (finalizer_contract watch γ η δ ζ watch_profile 5 8 permits).
  Qed.

  Lemma delete_twice :
    ⊢ |==> ∃ γ η δ ζ,
      state γ η δ ζ observed handles None ∗ root γ 4 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m room false) 8 0 2 None duplicates (Returned tt) observed⌝.
  Proof.
    iMod (setup [5;5;7] repeated_live) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    iMod (run_known room γ η δ ζ false duplicates handles [5;5;7] 0 2 None
      (Returned []) duplicates [5;5;7] (or_introl eq_refl) eq_refl
      (fast_prediction watch room (scripted room false) duplicates 8 hdr [5;5;7] None
       (Returned []) eq_refl eq_refl) eq_refl with "Hx [] Hw") as "H".
    - done.
    - iEval (rewrite only_last) in "H".
      iDestruct "H" as "(Hx & _ & Hw & Hstep)".
      iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* The two handles below alias. An unsuccessful copy does not reach
     the install step. On success the replacement is the original row. *)
  Lemma self_run b chosen :
    fast watch b before 8 initial_items (Some 8) = Some chosen ->
    let rs := handles ⊎ {[+ 8 +]} in
    let r := run_list b rs initial_items 0 1 chosen before in
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ r.2 rs (pending r.1) ∗
      root γ 4 ∗ root γ 8 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m b false) 8 0 1 (Some 8) before r.1 r.2⌝.
  Proof.
    iIntros (Hfast rs r).
    iMod (setup initial_items inputs) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    iMod (duplicate watch γ η δ ζ before handles None 8 with "Hw Hx") as "(Hw & Hx & Hy)".
    iMod (run_known b γ η δ ζ false before rs initial_items 0 1 (Some 8)
      chosen before initial_items (or_intror (or_introl eq_refl)) eq_refl
      (fast_prediction watch b (scripted b false) before 8 hdr initial_items _
        chosen eq_refl Hfast) eq_refl with "Hx Hy Hw") as "(Hx & Hy & Hw & Hstep)".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hw Hsrc Hx Hd Hstep". done.
  Qed.

  Lemma self_success :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ snapshot (handles ⊎ {[+ 8 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m room false) 8 0 1 (Some 8) before (Returned tt) snapshot⌝.
  Proof.
    iPoseProof (self_run room (Returned initial_items) eq_refl) as "H".
    by iEval (rewrite self_copy) in "H".
  Qed.

  Lemma self_failure :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ before (handles ⊎ {[+ 8 +]}) (Some 7) ∗
      root γ 4 ∗ root γ 8 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m tight false) 8 0 1 (Some 8) before (Raised 7) before⌝.
  Proof. exact (self_run tight (Raised 7) copy_fails). Qed.

  Lemma generator (fail : bool) i j :
    let choice := (if fail then Raised 7 else Returned [4]) in
    let r := run_list room handles [5;7;4] i j choice appended in
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ r.2 handles (pending r.1) ∗
      root γ 4 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m room fail) 8 i j (Some 4) before r.1 r.2⌝.
  Proof.
    iIntros (choice r).
    iMod (setup initial_items inputs) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    iDestruct (GraphList.sound watch γ η δ ζ before handles None with "Hw") as %[Hsafe _].
    have Hpredict : prediction watch room (scripted room fail) before 8 (Some 4) choice appended.
    { have Hsource := source_case watch room fail base before 8 hdr initial_items Hsafe eq_refl.
      by rewrite /choice; destruct fail. }
    iMod (run_known room γ η δ ζ fail before handles initial_items i j (Some 4)
      choice appended [5;7;4] (or_intror (or_intror eq_refl)) eq_refl Hpredict
      eq_refl with "Hx Hsrc Hw") as "(Hx & Hsrc & Hw & Hstep)".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hw Hx Hd Hstep". done.
  Qed.

  Lemma convert_then_release :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ repeated handles None ∗
      root γ 4 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m room false) 8 0 2 (Some 4) before (Returned tt) repeated⌝.
  Proof.
    iPoseProof (generator false 0 2) as "H". by iEval (rewrite both_callbacks) in "H".
  Qed.

  (* The source appends at index two. Clipping against the old
     two-element row would insert an additional entry at the end. *)
  Lemma converted_bounds :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ appended handles None ∗
      root γ 4 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m room false) 8 2 3 (Some 4) before (Returned tt) appended⌝.
  Proof. exact (generator false 2 3). Qed.

  Lemma conversion_failure :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ appended handles (Some 7) ∗
      root γ 4 ∗ root γ 8 ∗ fact γ ∗
      ⌜list_splice (m room true) 8 0 2 (Some 4) before (Raised 7) appended⌝.
  Proof. exact (generator true 0 2). Qed.
End Examples.
