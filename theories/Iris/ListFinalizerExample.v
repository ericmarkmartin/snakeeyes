From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Tracing CheckGraph Indexed
  SequenceStorage SequenceProducts HintExample ArrayDrainExample GraphCollection
  GraphCollectionAPI GraphCollectionExample SnapshotRetirement GraphIndex GraphList
  GraphListEdit GraphListExchange GraphListRelease ListFinalizer LastRoot.
From SnakeEyes.Iris Require Import Ownership Collection GraphBootstrap SequenceStorage
  GraphCollection GraphList GraphListClient GraphListRelease ListFinalizer GraphReentry
  GraphPlainRetirement.
Require SnakeEyes.Iris.GraphListExample.

(* A watched object, identity five, carries a finalizer observing the
   list at eight. Four is the incoming value and seven is also an item.
   The finalizer reads the first slot, appends a copy of the value and
   handles growth failure locally. *)
Definition watch_ops : sequence_effects nat nat :=
  {| family_class := family_class ops;
     on_index_error := on_index_error GraphListExample.effects;
     on_build_error := on_build_error ops;
     on_item_release := allowed 5 8;
     tuple_is_shared := tuple_is_shared ops |}.
Definition watch := CollectionConfig watch_ops 4 7 (λ _, 6).
Definition reserve : index_reserve watch.
Proof.
  refine {| index_id := 6 |}.
  - intros w Hsafe. exact (fault_live watch w Hsafe Other).
  - intros g e after. simpl. tauto.
Defined.
Definition watch_profile : edit_profile watch.
Proof.
  refine {| missing := reserve; admit_size := λ _ _ size, Nat.leb size 3 |}.
  - done.
  - intros. by left.
Defined.

Lemma permits x g after :
  allowed 5 8 x g after -> on_item_release (operations watch) x g after.
Proof. done. Qed.

Definition hdr := fresh_header watch_ops ListPayload.
Definition make xs := GraphCollection.committed watch (start xs [8;9]) ListPayload 8 [9].
Definition initial_items := [5;7].
Definition before := make initial_items.
Definition installed := edit before 8 hdr [4;7].
Definition again := edit installed 8 hdr [4;7;4].
Definition limited := make [5;7;4].
Definition filled := edit limited 8 hdr [4;7;4].
Definition observed_record := ObjectRecord 3 Objects.Ordinary ∅ [].
Definition caller := ({[+ 4 +]} : gmultiset nat).
Definition handles := caller ⊎ {[+ 8 +]}.

Lemma inputs : items_live (graph (start initial_items [8;9])) initial_items.
Proof. intros x Hx. rewrite !elem_of_cons elem_of_nil in Hx.
  destruct Hx as [->|[->|[]]]; apply check_live_exact; done.
Qed.

Lemma unreserved : private watch 5.
Proof. repeat split; discriminate || intros []; discriminate. Qed.

Lemma immediate :
  outcome watch watch_profile 5 8 before handles 8 hdr initial_items 0 4 = (Returned tt,again).
Proof. vm_compute. reflexivity. Qed.

Lemma protected_result :
  outcome watch watch_profile 5 8 before (handles ⊎ {[+ 5 +]}) 8 hdr initial_items 0 4 =
    (Returned tt,installed).
Proof. vm_compute. reflexivity. Qed.

Lemma during_failure :
  outcome watch watch_profile 5 8 installed handles 8 hdr [4;7] (-1) 5 =
    (Raised 6,again).
Proof. vm_compute. reflexivity. Qed.

Lemma repeated_edge :
  outcome watch watch_profile 5 8 (make sample) handles 8 hdr sample 0 4 =
    (Returned tt,edit (make sample) 8 hdr [4;5;4]).
Proof. vm_compute. reflexivity. Qed.

Lemma cannot_grow :
  outcome watch watch_profile 5 8 limited handles 8 hdr [5;7;4] 0 4 =
    (Returned tt,filled).
Proof. vm_compute. reflexivity. Qed.

Lemma released_last :
  unheld (heap installed) (outstanding installed handles) 5.
Proof. apply last_root_exact. vm_compute. reflexivity. Qed.

Lemma finalized_last :
  unheld (heap again) (outstanding again handles) 5.
Proof. apply last_root_exact. vm_compute. reflexivity. Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation state := (managed watch).
  Local Notation watched γ := (object_fact γ 5 1 observed_record).
  Local Notation run γ η δ ζ :=
    (ListFinalizer.execute watch γ η δ ζ watch_profile 5 8 permits).

  Lemma setup xs :
    items_live (graph (start xs [8;9])) xs ->
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ (make xs) handles None ∗
      root γ 4 ∗ root γ 8 ∗ watched γ.
  Proof.
    iIntros (Hitems).
    have Hsafe : safe watch (start xs [8;9]) by destruct (pair_ready xs); constructor.
    iMod (bootstrap_graph initial caller closed) as (γ) "([Hs Hfacts] & _ & Hsrc)".
    { intros x. rewrite /caller gmultiset_elem_of_singleton. intros ->.
      exact (source_live watch _ Hsafe). }
    iDestruct (big_sepM_lookup _ _ 5 observed_record with "Hfacts") as "Hd"; first done.
    iEval (rewrite /caller big_sepMS_singleton) in "Hsrc".
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (QueueSchedule.start γ η _ caller xs Hitems with "Hs") as "Hs".
    iMod (ghost_var_alloc (None : option nat)) as (δ) "He".
    iMod (ghost_var_alloc (start xs [8;9])) as (ζ) "Hw".
    iAssert (count watch γ η δ ζ (start xs [8;9]) caller None)
      with "[Hw Hs He]" as "Hw"; first by iFrame.
    iDestruct (GraphList.empty watch γ η δ ζ (start xs [8;9]) caller None eq_refl with "Hw") as "Hw".
    iMod (GraphList.collect watch γ η δ ζ _ caller Available one ListPayload with "Hw")
      as "[Hw Hx]".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hsrc Hd". iSplitL "Hw"; done.
  Qed.

  (* Assignment drops the last incoming edge. A finalizer running
     inside that drop sees the replacement and appends a copy. *)
  Lemma assign_now :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ (reclaim again 5) handles None ∗
      root γ 4 ∗ root γ 8 ∗ retired γ 5.
  Proof.
    iMod (setup initial_items inputs) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    iMod (duplicate watch γ η δ ζ before handles None 4 with "Hw Hsrc")
      as "(Hw & Hsrc & Hnew)".
    iMod (run γ η δ ζ before handles 8 hdr initial_items 0 4 eq_refl with "Hw Hnew")
      as "[Hw _]".
    iEval (rewrite immediate) in "Hw".
    iMod (retire_last watch γ η δ ζ again handles 5 observed_record
      unreserved eq_refl finalized_last with "Hw Hd") as "[Hw Hdead]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma saved :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ installed (handles ⊎ {[+ 5 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 5 ∗ watched γ.
  Proof.
    iMod (setup initial_items inputs) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    iMod (exchange_keeps watch γ η δ ζ watch_profile 5 8 permits
      before handles 8 hdr initial_items 0 4 eq_refl with "Hw Hsrc") as "(Hw & Hsrc & Hold & _)".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hsrc Hx Hd". iSplitL "Hw"; done.
  Qed.

  (* The returned root delays finalization until the caller lets go. *)
  Lemma assign_later :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ (reclaim again 5) handles None ∗
      root γ 4 ∗ root γ 8 ∗ retired γ 5.
  Proof.
    iMod saved as (γ η δ ζ) "(Hw & Hsrc & Hx & Hold & Hd)".
    iMod (release_and_retire watch γ η δ ζ watch_profile 5 8 installed handles 5
      observed_record unreserved eq_refl ltac:(discriminate) released_last
      with "Hw Hold Hd") as "[Hw Hdead]".
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hsrc Hx Hdead". done.
  Qed.

  (* Supply the saved item to an invalid consuming setter. The drop
     reenters before the outer index exception is installed. *)
  Lemma rejected_input :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ again handles (Some 6) ∗
      root γ 4 ∗ root γ 8 ∗ watched γ.
  Proof.
    iMod saved as (γ η δ ζ) "(Hw & Hsrc & Hx & Hold & Hd)".
    iMod (run γ η δ ζ installed handles 8 hdr [4;7] (-1) 5 eq_refl with "Hw Hold")
      as "[Hw _]".
    iEval (rewrite during_failure) in "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* A second slot still owns the same object. *)
  Lemma duplicate_survives :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ (edit (make sample) 8 hdr [4;5;4]) handles None ∗
      root γ 4 ∗ root γ 8 ∗ watched γ.
  Proof.
    iMod (setup sample live_sample) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    iMod (duplicate watch γ η δ ζ (make sample) handles None 4 with "Hw Hsrc")
      as "(Hw & Hsrc & Hnew)".
    iMod (run γ η δ ζ (make sample) handles 8 hdr sample 0 4 eq_refl with "Hw Hnew")
      as "[Hw _]".
    iEval (rewrite repeated_edge) in "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma recovered_growth :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ filled handles None ∗
      root γ 4 ∗ root γ 8 ∗ watched γ.
  Proof.
    iMod (setup [5;7;4]) as (γ η δ ζ) "(Hw & Hsrc & Hx & Hd)".
    { intros x Hx. rewrite !elem_of_cons elem_of_nil in Hx.
      destruct Hx as [->|[->|[->|[]]]]; apply check_live_exact; done. }
    iMod (duplicate watch γ η δ ζ limited handles None 4 with "Hw Hsrc")
      as "(Hw & Hsrc & Hnew)".
    iMod (run γ η δ ζ limited handles 8 hdr [5;7;4] 0 4 eq_refl with "Hw Hnew")
      as "[Hw _]".
    iEval (rewrite cannot_grow) in "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
