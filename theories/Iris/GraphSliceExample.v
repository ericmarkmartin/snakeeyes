From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage GraphCollection
  GraphCollectionAPI GraphList GraphListEdit GraphCopy GraphSlice GraphCollectionExample.
From SnakeEyes.Iris Require Import Ownership GraphCollection GraphCollectionExample
  GraphList GraphListEdit GraphListClient GraphListExample GraphCopy GraphSlice.

(* This tuple and its cache were allocated without consuming the current
   iterator. The queue still owns all three occurrences of [sample]. *)
Definition original := publish cfg incoming TuplePayload sample 8 [9].
Definition ready := publish cfg original TuplePayload [] 9 [].
Definition cache := @Some nat 9.
Definition snapshot := publish config built ListPayload [5;5] 9 [].
Definition changed := edit snapshot 8 header [4;5;4].

Lemma ready_cache : cached cfg cache ready.
Proof. exists (fresh_header ops TuplePayload). by split. Qed.

Lemma ready_queue : waiting ready = sample /\ retained ready = [] /\ spare ready = [].
Proof. by repeat split. Qed.

Lemma unchanged_copy :
  contents (storage config) ListPayload changed 8 = Some [4;5;4] /\
  contents (storage config) ListPayload changed 9 = Some [5;5].
Proof. by split. Qed.

Example beyond_end :
  GraphCopy.perform cfg ready (GraphSlice.command cfg cache TuplePayload ready 8 sample 5 1) =
    (Returned 9,ready).
Proof. reflexivity. Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation source := ({[+ 4 +]} : gmultiset nat).
  Local Notation pair := (source ⊎ {[+ 8 +]}).
  Local Notation triple := (pair ⊎ {[+ 9 +]}).
  Local Notation state cfg := (managed cfg).

  Lemma setup :
    ⊢ |==> ∃ γ η δ ζ,
      state cfg γ η δ ζ ready triple None ∗ root γ 4 ∗ root γ 8 ∗ root γ 9.
  Proof.
    iMod (initialize sample [8;9] (pair_ready sample) live_sample) as (γ η δ ζ) "[Hw Hx]".
    iDestruct (GraphList.empty cfg γ η δ ζ incoming source None eq_refl with "Hw") as "Hw".
    iMod (fresh_copy cfg γ η δ ζ incoming source TuplePayload sample 8 [9]
      eq_refl live_sample with "Hw") as "[Hw Hy]".
    iMod (fresh_copy cfg γ η δ ζ original pair TuplePayload [] 9 []
      eq_refl with "Hw") as "[Hw Hz]"; first by intros x Hx; set_solver.
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Whole and empty slices transfer two more roots while spare storage
     stays empty. A proper nonempty slice must fail instead. *)
  Lemma no_capacity :
    ⊢ |==> ∃ γ η δ ζ,
      state cfg γ η δ ζ ready ((triple ⊎ {[+ 8 +]}) ⊎ {[+ 9 +]}) (Some 7) ∗
      root γ 4 ∗ root γ 8 ∗ root γ 9 ∗ root γ 8 ∗ root γ 9.
  Proof.
    iMod setup as (γ η δ ζ) "(Hw & Hx & Hy & Hz)".
    iMod (counted_slice cfg γ η δ ζ cache TuplePayload ready triple 8 sample (-1) 3
      ready_cache eq_refl with "Hw") as "[Hw Hu]".
    iMod (counted_slice cfg γ η δ ζ cache TuplePayload ready (triple ⊎ {[+ 8 +]}) 8 sample 2 1
      ready_cache eq_refl with "Hw") as "[Hw Hv]".
    iMod (counted_slice cfg γ η δ ζ cache TuplePayload ready
      ((triple ⊎ {[+ 8 +]}) ⊎ {[+ 9 +]}) 8 sample 1 3
      ready_cache eq_refl with "Hw") as "[Hw _]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Each of the two references to five is copied. Replacing slot zero
     of eight then reading the copy still yields a new root for five. *)
  Lemma independent :
    ⊢ |==> ∃ γ η δ ζ,
      state config γ η δ ζ changed (triple ⊎ {[+ 5 +]}) None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 9 ∗ root γ 5.
  Proof.
    iMod GraphListExample.setup as (γ η δ ζ) "(Hw & Hy & Hx & _)".
    iMod (counted_slice config γ η δ ζ None ListPayload built pair 8 sample (-3) 2
      I eq_refl with "Hw") as "[Hw Hz]".
    iMod (duplicate config γ η δ ζ snapshot triple None 4 with "Hw Hy") as "(Hw & Hy & Hv)".
    iMod (GraphListEdit.update config γ η δ ζ profile snapshot triple 8 header sample (Replace 0 4)
      eq_refl with "Hw Hv") as "[Hw _]".
    iMod (GraphListClient.read config γ η δ ζ profile changed triple 9 [5;5] 0
      eq_refl with "Hw") as "[Hw Hu]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
