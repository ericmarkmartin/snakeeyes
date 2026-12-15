From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Iris Require Import StaticStorage.
From SnakeEyes.Runtime Require Import Result ModuleDef StateModules.
From SnakeEyes.Iris Require Import Contract StateModules.
From SnakeEyes.CAPI Require Import Unary Binary Ssize Reference Status Binding ModuleDef OptionalObject.
Require SnakeEyes.CAPI.TypeSpec SnakeEyes.CAPI.MethodDef.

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

  (* Keep the choice of ownership fixed across a call. A caller with
     exclusive storage cannot lose it to a weaker postcondition. *)
  Definition slots_for (N : option namespace) (d : loc) : iProp Σ :=
    match N with
    | None => slot_field d
    | Some ns => (∃ slots : loc, ⌜if has_slots numbers d then slots.2 ≠ 0 else slots = NULL_loc⌝ ∗
        pinned ns (λ q, MethodDef.pointer (d +ₗ 72) q slots))%I
    end.

  Definition view N w (d : loc) : iProp Σ :=
    (loc_in_bounds d 104 ∗ ⌜d.2 ≠ 0⌝ ∗
      number (d +ₗ 24) (index numbers w d) ∗ slots_for N d)%I.

  Definition fields := view None.

  Lemma concrete_fields w d :
    fields w d ⊣⊢ loc_in_bounds d 104 ∗ ⌜d.2 ≠ 0⌝ ∗
      number (d +ₗ 24) (index numbers w d) ∗ slot_field d.
  Proof. done. Qed.

  Section Access.
    Variable N : option namespace.
    Let cells := view N.

    Lemma lend_view typ d w :
      (0 < index numbers w d)%Z ->
      header numbers typ w d -∗ slots_for N d -∗
      cells w d ∗ (∀ after, cells after d -∗ header numbers typ after d ∗ slots_for N d).
    Proof.
      iIntros (Hactive) "(#Hbounds & Hhead & Hn) Hslots".
      iDestruct "Hhead" as (t (Hd & Htyp & Ht)) "[Hcount Htype]".
      have -> : t = typ by destruct Ht as [H|[H _]]; [done|lia].
      iSplitL "Hn Hslots".
      { rewrite /cells /view. by iFrame "Hbounds Hn Hslots". }
      iIntros (after) "(_ & _ & Hn & $)".
      rewrite /header. iFrame "Hbounds Hn". iExists typ. iFrame. iPureIntro. auto.
    Qed.

    Definition find_with api :=
      find_spec m runtime cells pointer_value live address (projected_binding (call_ptr api) id).

    Definition add_with api :=
      add_spec m runtime cells receiver (int_binding status_code
        (λ a : loc * loc, call_pair api a.1 a.2)).

    Definition remove_with api :=
      remove_spec m runtime cells (int_binding status_code (call_ptr api)).

    Definition held_with := retained m runtime cells owned pointer_value.

    Lemma wp_retain_with get promote d w saved :
      find_with get -∗ xnewref_spec runtime owned live address promote -∗
      cells w d -∗ runtime w saved -∗
      WP call_ptr get d {{ v, WP Call (Val promote) [Val v] {{ held_with d w saved }} }}.
    Proof.
      iIntros "Hget Hpromote Hd Hw".
      iPoseProof (promote_borrow runtime owned live address promote with "Hpromote") as "H".
      iApply (run_retain m runtime cells owned pointer_value live address
        (projected_binding (call_ptr get) id) (promotion_entry promote) d w saved
        with "Hget H Hd Hw").
    Qed.
  End Access.

  Definition lend_header := lend_view None.
  Definition find_api := find_with None.
  Definition add_api := add_with None.
  Definition remove_api := remove_with None.
  Definition held := held_with None.
  Definition wp_retain_calls := wp_retain_with None.
End Registry.
