From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ModuleDef StateModules.
From SnakeEyes.Iris Require Import Contract StateModules.
From SnakeEyes.CAPI Require Import Unary Binary Ssize Reference Status Binding ModuleDef OptionalObject.
Require SnakeEyes.CAPI.TypeSpec.

Section Registry.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : registry W O loc E.
  Let numbers := ids m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* Only the pointer's nullness matters, including when the first
     slot is already the sentinel. None of these calls traverses it. *)
  Definition slot_field (d : loc) : iProp Σ :=
    (∃ slots : loc, ⌜if has_slots numbers d then slots.2 ≠ 0 else slots = NULL_loc⌝ ∗
      TypeSpec.pointer_field (d +ₗ 72) slots)%I.

  Definition fields w (d : loc) : iProp Σ :=
    (loc_in_bounds d 104 ∗ ⌜d.2 ≠ 0⌝ ∗
      number (d +ₗ 24) (index numbers w d) ∗ slot_field d)%I.

  Lemma lend_header typ d w :
    0 < index numbers w d ->
    header numbers typ w d -∗ slot_field d -∗
    fields w d ∗ (∀ after, fields after d -∗ header numbers typ after d ∗ slot_field d).
  Proof.
    iIntros (Hactive) "(#Hbounds & Hhead & Hn) Hslots".
    iDestruct "Hhead" as (t (Hd & Htyp & Ht)) "[Hcount Htype]".
    have -> : t = typ by destruct Ht as [H|[H _]]; [done|lia].
    iSplitL "Hn Hslots".
    { rewrite /fields. by iFrame "Hbounds Hn Hslots". }
    iIntros (after) "(_ & _ & Hn & $)".
    rewrite /header. iFrame "Hbounds Hn". iExists typ. iFrame. iPureIntro. auto.
  Qed.

  Definition find_api api :=
    find_spec m runtime fields pointer_value live address (projected_binding (call_ptr api) id).

  Definition add_api api :=
    add_spec m runtime fields receiver (int_binding status_code
      (λ a : loc * loc, call_pair api a.1 a.2)).

  Definition remove_api api :=
    remove_spec m runtime fields (int_binding status_code (call_ptr api)).

  Definition held := retained m runtime fields owned pointer_value.

  Lemma wp_retain_calls get promote d w saved :
    find_api get -∗ xnewref_spec runtime owned live address promote -∗
    fields w d -∗ runtime w saved -∗
    WP call_ptr get d {{ v, WP Call (Val promote) [Val v] {{ held d w saved }} }}.
  Proof.
    iIntros "Hget Hpromote Hd Hw".
    iPoseProof (promote_borrow runtime owned live address promote with "Hpromote") as "H".
    iApply (run_retain m runtime fields owned pointer_value live address
      (projected_binding (call_ptr get) id) (promotion_entry promote) d w saved
      with "Hget H Hd Hw").
  Qed.
End Registry.
