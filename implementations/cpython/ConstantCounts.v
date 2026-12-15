From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Identity.
From SnakeEyes.Runtime Require Import Objects Constants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Constants Reference.
From SnakeEyes.CPython Require Import Increment Retain ReferenceCounts ReleaseCounts
  CountedIdentity ConstantTable Constant.

Local Open Scope Z_scope.

Section Saturation.
  Context `{!refinedcG Σ}.

  Lemma low_count_agree p n m :
    low_count p n -∗ low_count p m -∗ ⌜n = m⌝.
  Proof.
    iIntros "(_ & _ & Hn) (_ & _ & Hm)".
    iDestruct "Hn" as (v q [Hv _]) "Hn".
    iDestruct "Hm" as (u r [Hu _]) "Hm".
    iDestruct (heap_mapsto_agree with "Hn Hm") as %Heq.
    { by rewrite (val_to_Z_length _ _ _ Hv) (val_to_Z_length _ _ _ Hu). }
    iPureIntro. congruence.
  Qed.

  (* A fractional share pins the immortal count at saturation. The usual
     retain update can then issue a root without a physical increment. *)
  Lemma saturated_retain p Q :
    low_count p (max_int u32) -∗ can_retain p Q ={⊤}=∗ low_count p (max_int u32) ∗ Q.
  Proof.
    iIntros "Hsat Hcount". iDestruct "Hcount" as (n _) "[Hword Hclose]".
    iDestruct (low_count_agree with "Hword Hsat") as %->.
    rewrite (proj2 (saturation_sticky 0)). iFrame. by iApply "Hclose".
  Qed.
End Saturation.

Section Constants.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Context {W E : Type}.
  Variable model : constant_model W Id E.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : W -> option E -> iProp Σ.
  Variable table : loc.

  Definition resident w x := live (heap w) x.
  Definition constant_lifetime := ∀ w c, resident w (constant_object model c).
  Local Notation object := (constant_object model).
  Local Notation address := (λ _ : W, ptr).
  Local Notation owned := (counted_owned γ ptr).

  Definition initialized_entry (i : nat) c : iProp Σ :=
    (constant_slot table (Z.of_nat i) (ptr (object c)) ∗
      low_count (ptr (object c)) (max_int u32))%I.

  Definition initialized_table : iProp Σ :=
    (loc_in_bounds table 80 ∗ [∗ list] i ↦ c ∈ constant_order, initialized_entry i c)%I.

  Definition constant_runtime w err : iProp Σ :=
    (initialized_table ∗
      release_runtime γ ptr outside (λ _ _, rest w err) (heap w) err)%I.

  Lemma constant_member c : c ∈ constant_order.
  Proof. destruct c; rewrite /constant_order; set_solver. Qed.

  Lemma constant_nonnull c :
    initialized_table -∗ ⌜(ptr (object c)).2 <> 0⌝.
  Proof.
    have Hin := constant_member c. apply list_elem_of_lookup in Hin as [i Hi].
    iIntros "[_ Htable]".
    iDestruct (big_sepL_lookup initialized_entry _ _ _ Hi with "Htable") as "[_ [#Hb _]]".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    rewrite /min_alloc_start in Hmin. iPureIntro. lia.
  Qed.

  Lemma counted_constant_view :
    constant_lifetime -> ⊢ constant_view model constant_runtime resident address table.
  Proof.
    intros Hlifetime. iIntros "!>" (n c w err Hc) "[Htable Hw]".
    have Hn : 0 <= n by destruct n; try lia; discriminate.
    rewrite constant_lookup in Hc; last done.
    iDestruct (constant_nonnull c with "Htable") as %Hnz.
    iDestruct "Htable" as "[#Hbounds Htable]".
    iDestruct (big_sepL_lookup_acc initialized_entry _ _ _ Hc with "Htable")
      as "[[Hslot Hsat] Hclose]".
    rewrite Z2Nat.id; last done. iExists (ptr (object c)).
    iFrame "Hbounds Hslot". iSplit.
    { iPureIntro. intros later. split; first by apply Hlifetime.
      by rewrite val_to_of_loc. }
    iIntros "Hslot". iFrame "Hw". iApply "Hclose".
    rewrite /initialized_entry Z2Nat.id; last done. by iFrame.
  Qed.

  Lemma counted_constant_grant access :
    constant_lifetime -> ⊢ constant_grant model constant_runtime owned address access.
  Proof.
    intros Hlifetime. destruct access; last apply grant_borrowed.
    iIntros "!>" (c w err) "[[#Hb Htable] Hw]".
    have Hin := constant_member c. apply list_elem_of_lookup in Hin as [i Hi].
    iDestruct (big_sepL_lookup_acc initialized_entry _ _ _ Hi with "Htable")
      as "[[Hslot Hsat] Hclose]".
    iPoseProof (retain_live _ _ _ _ _ _ _ (Hlifetime w c) with "Hw") as "Hcount".
    iMod (saturated_retain with "Hsat Hcount") as "[Hsat [Href Hw]]".
    iModIntro. iFrame "Href Hw Hb". by iApply ("Hclose" with "[$Hslot $Hsat]").
  Qed.

  Lemma constant_borrows :
    ⊢ borrowed_counts constant_runtime owned resident address.
  Proof.
    iIntros "!>" (w x err Hx Hnz) "[Htable Hw]".
    iPoseProof (retain_live _ _ _ _ _ _ _ Hx with "Hw") as "Hcount".
    iApply (can_retain_mono with "Hcount"). iIntros "[Href Hw]". by iFrame.
  Qed.

  Lemma constant_addresses :
    ⊢ separate_addresses constant_runtime resident address.
  Proof.
    iIntros "!>" (w err x y Hx Hy) "[_ Hw]".
    iDestruct "Hw" as (roots) "(_ & _ & Hupper & _)".
    by iApply (separate_headers with "Hupper").
  Qed.

  Lemma constant_allocations :
    ⊢ live_allocations constant_runtime resident address.
  Proof.
    iIntros "!>" (w err x Hx) "[_ Hw]".
    iDestruct "Hw" as (roots) "(_ & Hcounts & _)".
    by iApply (counted_alive with "Hcounts").
  Qed.
End Constants.
