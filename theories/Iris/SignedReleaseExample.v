From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects CheckGraph Indexed SequenceStorage
  GraphCollection GraphCollectionExample GraphIndex GraphList GraphSlot GraphSigned SignedScript
  LastRoot ListFinalizer SnapshotRetirement.
From SnakeEyes.Iris Require Import Ownership GraphList GraphPlainRetirement GraphReentry
  ListFinalizerExample SignedRelease.

(* The watched item occupies the middle of the list. Its finalizer
   appends a copy of the first item in the shifted row. *)
Definition items := [4;5;7].
Definition middle := make items.
Definition shifted := edit middle 8 hdr [4;7].
Definition appended := edit shifted 8 hdr [4;7;4].
Definition kept := handles ⊎ {[+ 5 +]}.
Local Notation changed_state := (ListFinalizer.result 5 8 watch watch_profile).
Local Notation result := (SignedRelease.reply watch watch_profile 5 8).

Lemma live_items : items_live (graph (start items [8;9])) items.
Proof. rewrite /items_live -Forall_forall -check_roots_exact. reflexivity. Qed.

Lemma eager : result middle handles 8 hdr items (-2) None = (Returned tt,appended).
Proof. vm_compute. reflexivity. Qed.

Lemma counted : result middle kept 8 hdr items (-2) None = (Returned tt,shifted).
Proof. vm_compute. reflexivity. Qed.

Lemma invalid : result shifted kept 8 hdr [4;7] (-3) (Some 5) = (Raised 6,shifted).
Proof. vm_compute. reflexivity. Qed.

Lemma later : changed_state shifted handles 5 = appended.
Proof. vm_compute. reflexivity. Qed.

Lemma last_after_shift : unheld (heap shifted) (outstanding shifted handles) 5.
Proof. apply last_root_exact. vm_compute. reflexivity. Qed.

Lemma last_after_append : unheld (heap appended) (outstanding appended handles) 5.
Proof. apply last_root_exact. vm_compute. reflexivity. Qed.

Section Cases.
  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
            !ghost_varG Σ (option nat), !ghost_varG Σ (queue_state nat)}.
  Local Notation store := (managed watch).
  Local Notation watched γ := (object_fact γ 5 1 observed_record).
  Local Notation base := (SignedScript.callbacks watch reserve 3).
  Local Notation write γ η δ ζ :=
    (SignedRelease.change watch watch_profile 3 base γ η δ ζ 5 8 permits).

  Lemma immediate :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ (reclaim appended 5) handles None ∗
      root γ 4 ∗ root γ 8 ∗ retired γ 5.
  Proof.
    iMod (setup items live_items) as (γ η δ ζ) "(Hw & Hy & Hx & Hd)".
    iMod (write γ η δ ζ middle handles 8 hdr items (-2) None eq_refl ltac:(done)
      with "[] Hw") as "(_ & Hw & _)"; first done.
    iEval (rewrite eager) in "Hw".
    iMod (retire_last watch γ η δ ζ appended handles 5 observed_record
      unreserved eq_refl last_after_append with "Hw Hd") as "[Hw Hdead]".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  (* Reading the item first defers the callback. The item and its
     record are still available after the list edge disappears. *)
  Lemma saved :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ shifted kept None ∗
      root γ 4 ∗ root γ 8 ∗ root γ 5 ∗ watched γ.
  Proof.
    iMod (setup items live_items) as (γ η δ ζ) "(Hw & Hy & Hx & Hd)".
    iMod (SignedRelease.keep watch watch_profile 3 base γ η δ ζ 5 8 permits
      middle handles 8 hdr items (-2) None 5 eq_refl ltac:(done) eq_refl
      with "[] Hw") as "(_ & Hr & Hw & _)"; first done.
    iModIntro. iExists γ,η,δ,ζ. iFrame "Hx Hy Hr Hd". done.
  Qed.

  (* A failed assignment borrows its input, so even this last
     external root survives and the callback has not run. *)
  Lemma rejected :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ shifted kept (Some 6) ∗
      root γ 4 ∗ root γ 8 ∗ root γ 5 ∗ watched γ.
  Proof.
    iMod saved as (γ η δ ζ) "(Hw & Hy & Hx & Hr & Hd)".
    iMod (write γ η δ ζ shifted kept 8 hdr [4;7] (-3) (Some 5) eq_refl ltac:(done)
      with "Hr Hw") as "(Hr & Hw & _)".
    iEval (rewrite invalid) in "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.

  Lemma delayed :
    ⊢ |==> ∃ γ η δ ζ, store γ η δ ζ (reclaim appended 5) handles None ∗
      root γ 4 ∗ root γ 8 ∗ retired γ 5.
  Proof.
    iMod rejected as (γ η δ ζ) "(Hw & Hy & Hx & Hr & Hd)".
    iMod (GraphList.clear watch γ η δ ζ shifted kept 6 with "Hw") as "Hw".
    iMod (release_and_retire watch γ η δ ζ watch_profile 5 8 shifted handles 5
      observed_record unreserved eq_refl ltac:(discriminate) last_after_shift
      with "Hw Hr Hd") as "[Hw Hdead]".
    iEval (rewrite later) in "Hw".
    iModIntro. iExists γ,η,δ,ζ. by iFrame.
  Qed.
End Cases.
