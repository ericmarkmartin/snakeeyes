From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.Runtime Require Import Length Effects.
From SnakeEyes.CAPI Require Import Indexed Reference.
From SnakeEyes.CPython Require Import ReservePool ListRuntime ListAllocation ListSliceFastApi ListResizeCheck.
From SnakeEyes.Palladium Require Import ListPop PopPosition PopPositionCases.
From SnakeEyes.Examples.ListPop Require Import Code ReadBounds Protected UseResult SelfMeasurement
  Hit FastServices FastRead.

(* The generated resize helper skips allocation exactly on its
   capacity check. A singleton instead follows the clear path. *)
Definition keep_position (cap : Z) (count : nat) :=
  (1 < Z.of_nat count)%Z ∧ (Z.of_nat count * 8 ≤ max_int i64)%Z ∧
    keeps_storage cap (Z.of_nat count - 1) = true.

Section Hit.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (tested_reference γ ptr).
  Variable effects : sequence_effects Id loc.
  Variable x y : Id.
  Variable pre post : list Id.
  Variable header : sequence_header Id.
  Variable w : sequence_world Id.
  Variable cap n : Z.
  Local Notation items := (pre ++ y :: post)%list.
  Local Notation i := (Z.of_nat (length pre)).
  Local Notation changed := (changed_world x header pre post w).
  Local Notation first := (popped y w changed).
  Local Notation release :=
    (λ y (_ : option loc), on_item_release (protected_effects outside effects) y).

  Hypothesis Hfixed : fixed_blocks token (cap * 8).
  Hypothesis Hkeep : keep_position cap (length items).
  Hypothesis Hrow : payloads w !! x = Some (header, Published ListPayload items).
  Hypothesis Hindex : pop_index (length items) n = i.

  (* The root taken by PyList_GetItemRef protects the target from the
     release of the displaced edge, including when it is the last edge.
     The C result still owns this root after the shift of the suffix. *)
  Lemma position_delete splice dec :
    fast_delete splice dec -∗
    hit_delete token γ η ptr outside resident reserve x y w changed i splice.
  Proof.
    iIntros "H". iDestruct "H" as (env r e Hresize) "(Hslice & Hresize & _ & #Hdrop)".
    iIntros (p q iv j Hi Hj) "Hp [[-> Hroot] Hbounds] Hw".
    destruct Hkeep as (Hn & Hlimit & Hkeep').
    iPoseProof (wp_delete_fixed_rooted token γ η ptr outside resident reserve effects env r e
      splice x pre y post header w (Z.of_nat (length items)) cap Hfixed Hrow eq_refl
      Hn Hlimit Hkeep' Hresize with "Hslice Hresize Hdrop [//] [//] Hp Hw Hroot") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hroot)". by iFrame.
  Qed.

  Theorem wp_position_pop client get splice size dec p iv :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    generated_reads get size -∗ fast_delete splice dec -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ object_post runtime owned (first w) v }}.
  Proof.
    iIntros (Hi) "Hclient Hread Hdelete Hp Hw".
    have Hitems : storage_contents ListPayload w x = Some items
      by rewrite /storage_contents Hrow /= initialized_full.
    have Hhit := position_index pre y post.
    iApply (wp_pop_hit token γ η ptr outside resident reserve x y w changed i
      client get splice size dec p iv items n Hi Hindex Hitems Hhit
      with "Hclient [Hread] [Hdelete] Hp Hw").
    - by iApply (read_selected_hit token γ η ptr outside resident reserve effects x w
        get size items i y Hitems Hhit with "Hread").
    - by iApply (position_delete splice dec with "Hdelete").
  Qed.

  Corollary wp_position_owned client get splice size dec p iv :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    generated_reads get size -∗ fast_delete splice dec -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ⌜val_to_loc v = Some (ptr y)⌝ ∗
      owned (ptr y) y ∗ runtime changed None }}.
  Proof.
    iIntros (Hi) "Hclient Hread Hdelete Hp Hw".
    iPoseProof (wp_position_pop _ _ _ _ _ _ _ Hi
      with "Hclient Hread Hdelete Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r after (_ & -> & ->)) "[Href $]".
    iDestruct "Href" as (q [Hv _]) "[[-> Hroot] Hbounds]". by iFrame.
  Qed.

  Variable fn : addr.
  Variable class : Id.
  Variable invoke : addr -> Id -> effect (sequence_world Id) (length_value (max_int ssize_t)) loc.
  Local Notation selected := (class_slot class fn).

  (* A final release follows the length call. Here a remaining outside
     reference protects this second release even if the method reenters. *)
  Theorem wp_position_measure client measure p iv :
    (0 < outside y)%nat -> (∀ s, on_item_release effects y s s) ->
    val_to_Z iv ssize_t = Some n -> generated_calls client measure -∗
    measure_on runtime owned selected no_missing invoke first w measure -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p iv {{ v, receiver p x ∗
      measured_post runtime release selected no_missing invoke first w v }}.
  Proof.
    iIntros (Houtside Hsame Hi) "Hcalls Hmeasure Hp Hw".
    iDestruct "Hcalls" as (pop get splice size dec) "(Hclient & Hpop & Hread & Hdelete)".
    iDestruct (fast_cleanup token γ η ptr outside resident reserve effects w
      splice dec y changed Houtside Hsame with "Hdelete") as "[Hdelete Hdec]".
    iApply (wp_use_result_on runtime owned release selected no_missing invoke first w
      client pop measure dec p iv _ (receiver p x) Hi
      with "Hclient Hmeasure Hdec [] [Hpop Hread Hdelete Hp Hw]").
    - by iApply test_counted.
    - by iApply (wp_position_pop _ _ _ _ _ _ _ Hi with "Hpop Hread Hdelete Hp Hw").
  Qed.
End Hit.
