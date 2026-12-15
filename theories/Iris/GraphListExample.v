From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Mutation SequenceStorage
  SequenceProducts HintExample ArrayDrainExample GraphCollection GraphCollectionAPI
  SnapshotRetirement GraphIndex GraphList GraphListEdit GraphCollectionExample.
From SnakeEyes.Iris Require Import Ownership GraphHandles GraphCollection GraphCollectionExample
  GraphReclaim GraphList GraphListEdit GraphListAPI GraphListClient.

(* Five is the repeated item, six the index exception, seven the
   allocation exception. This profile permits up to four list slots. *)
Definition effects : sequence_effects nat nat :=
  {| family_class := family_class ops;
     on_index_error why g e after := after = g /\
       e = match why with OutOfBounds => 6 | ResizeFailed => 7 end;
     on_build_error := on_build_error ops;
     on_item_release := on_item_release ops;
     tuple_is_shared := tuple_is_shared ops |}.
Definition config := CollectionConfig effects 4 7 (λ _, 6).
Definition bounds : index_reserve config.
Proof.
  refine {| index_id := 6 |}.
  - intros w Hsafe. exact (fault_live config w Hsafe Other).
  - intros g e last. simpl. tauto.
Defined.

Definition profile : edit_profile config.
Proof.
  refine {| missing := bounds; admit_size := λ _ _ size, Nat.leb size 4 |}.
  - done.
  - done.
Defined.

Definition header := fresh_header effects ListPayload.
Definition built := GraphCollection.committed config incoming ListPayload 8 [9].
Definition self := edit built 8 header [8;5;4].
Definition self_again := edit self 8 header [8;5;4].
Definition full := edit built 8 header [4;5;5;4].
Definition extended := edit built 8 header [5;5;4;4].
Definition reversed := edit extended 8 header [4;4;5;5].
Definition disposed := reclaim (edit built 8 header [4;5;4]) 8.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation source := ({[+ 4 +]} : gmultiset nat).
  Local Notation pair := (source ⊎ {[+ 8 +]}).
  Local Notation state := (managed config).
  Local Notation mutate γ η δ ζ := (GraphListEdit.update config γ η δ ζ profile).

  Lemma setup :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ built pair None ∗ root γ 4 ∗ root γ 8 ∗
      ⌜disposable config built source None 8⌝.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iDestruct "Hw" as "[%Hsafe Hw]".
    have Hready : safe config incoming by destruct Hsafe; constructor.
    iAssert (count config γ η δ ζ incoming source None) with "[Hw]" as "Hw"; first by iFrame.
    iDestruct (fresh_disposable config γ η δ ζ incoming source 8 [9] ListPayload eq_refl
      with "Hw") as %[Hdrop _].
    iDestruct (GraphList.empty config γ η δ ζ incoming source None eq_refl with "Hw") as "Hw".
    iMod (GraphList.collect config γ η δ ζ incoming source Available one ListPayload with "Hw")
      as "[Hw Hy]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma keep_old :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ disposed (source ⊎ {[+ 5 +]}) None ∗
      retired γ 8 ∗ root γ 4 ∗ root γ 5.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hy & Hx & %Hfree)".
    iMod (keep_after_retirement config γ η δ ζ profile built source 8 header sample 0 5 4
      eq_refl eq_refl ltac:(discriminate) Hfree with "Hw Hx Hy") as "H".
    iModIntro. by iExists γ,η,δ,ζ.
  Qed.

  (* A transferred copy of four is consumed even though the index is
     rejected. The original handle and unmodified row remain usable. *)
  Lemma bad_index :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ built pair (Some 6) ∗ root γ 4 ∗ root γ 8.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hy & Hx & _)".
    iMod (duplicate config γ η δ ζ built pair None 4 with "Hw Hy") as "(Hw & Hy & Hnew)".
    iMod (mutate γ η δ ζ built pair 8 header sample (Replace (-1) 4) eq_refl
      with "Hw Hnew") as "[Hw _]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* First make the list a member of itself. Next, the receiver,
     displaced element and incoming owned reference all alias. *)
  Lemma self_replacement :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ self_again pair None ∗ root γ 4 ∗ root γ 8.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hy & Hx & _)".
    iMod (duplicate config γ η δ ζ built pair None 8 with "Hw Hx") as "(Hw & Hx & Hnew)".
    iMod (mutate γ η δ ζ built pair 8 header sample (Replace 0 8) eq_refl
      with "Hw Hnew") as "[Hw _]".
    iMod (duplicate config γ η δ ζ self pair None 8 with "Hw Hx") as "(Hw & Hx & Hnew)".
    iMod (swap config γ η δ ζ self pair 8 header [8;5;4] 0 8 8 eq_refl eq_refl
      with "Hw Hnew") as "[Hw Hold]".
    iMod (consume config γ η δ ζ self_again pair None 8 with "Hw Hold") as "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* A deeply negative insertion clips to zero. The following append
     would need five slots and fails without consuming the value. *)
  Lemma refused_growth :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ full pair (Some 7) ∗ root γ 4 ∗ root γ 8.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hy & Hx & _)".
    iMod (mutate γ η δ ζ built pair 8 header sample (Insert (Some (-9)%Z) 4) eq_refl
      with "Hw Hy") as "[Hw Hy]".
    iMod (mutate γ η δ ζ full pair 8 header [4;5;5;4] (Insert None 4) eq_refl
      with "Hw Hy") as "[Hw Hy]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Reversal leaves the newly appended copy of four at the front.
     Promote the last item of the reversed row. *)
  Lemma reverse_then_read :
    ⊢ |==> ∃ γ η δ ζ, state γ η δ ζ reversed (pair ⊎ {[+ 5 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 5.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hy & Hx & _)".
    iMod (mutate γ η δ ζ built pair 8 header sample (Insert None 4) eq_refl
      with "Hw Hy") as "[Hw Hy]".
    iMod (mutate γ η δ ζ extended pair 8 header [5;5;4;4] Reverse eq_refl
      with "Hw []") as "[Hw _]"; first done.
    iMod (GraphListClient.read config γ η δ ζ profile reversed pair 8 [4;4;5;5] 3
      eq_refl with "Hw") as "[Hw Hlast]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
