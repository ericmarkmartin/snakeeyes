From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Effects EffectTrace Length Truth Condition GuardedAppend GraphCollection GraphList GraphListEdit
  GraphSlot GraphSigned SignedScript GraphSize GraphTruth AppendLength AppendTruth.
From SnakeEyes.Palladium Require Import Language TruthTest Select.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage Publication Condition.
From SnakeEyes.Iris Require Import GraphListExample GraphSignedExample AppendLengthExample.
From SnakeEyes.CAPI Require Import Unary Binary Truth.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeLoan
  SizeDispatch TruthCode TruthOps TruthDispatch ListCells ListAppend ListSlots ListSelfAppend ListRetain ListAllocation.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch TruthFields
  TruthCallback TruthMapping AppendLength Condition ConditionTrace SpareDispatch SpareGraph SelectionDispatch SpareChoice.
Local Open Scope Z_scope.

Section Calls.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : nat -> loc.
  Variable outside : nat -> nat.
  Variable resident : nat -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation state := (queue_state nat).
  Local Notation enabled b := (λ (_ : state) (_ : nat), b).
  Local Notation x := 8%nat.
  Local Notation item := 5%nat.
  Local Notation h := GraphSignedExample.derived.
  Local Notation p := (ptr x).
  Local Notation t := (ptr (sequence_class h)).
  Local Notation active w := (runtime (graph w) None).
  Local Notation hold := (root γ x).
  Context {F : Type}.
  Variable callback : F -> runtime_action state nat unit.
  Variable payload : Z -> runtime_action state nat nat.
  Variable exception : state -> nat -> Prop.
  Variable effects : sequence_effects nat loc.
  Variable env : truth_symbols.
  Variable tables : table_kind -> loc.
  Local Notation fields := (metadata env t tables).
  Local Notation model := (SpareGraph.model config profile callback payload exception).
  Local Notation ask flag := (question config profile (enabled flag)).
  Local Notation selected how w last :=
    (operand_trace model (ask true) tt how x x w 3%nat (Returned x) last).
  Local Notation guarded b n :=
    (guard_trace model (ask b) x three 2%nat (Returned n) four).
  Local Notation choose w xs :=
    (SpareChoice.wp_alias token γ η ptr outside resident reserve config profile (enabled true)
      callback payload exception effects w x h xs env tables).
  Hypothesis fixed : fixed_blocks token 32.
  Hypothesis ordinary : ordinary_pointer env p.

  Lemma room xs :
    xs <> [] -> Z.of_nat (length xs) < 4 ->
    forall base cap, list_slots token base (ptr <$> xs) cap -∗ ⌜Z.of_nat (length xs) < cap⌝.
  Proof.
    iIntros (Hnonempty Hbound base cap) "Hslots".
    iDestruct (four_slots token base (ptr <$> xs) cap fixed with "Hslots") as %->.
    - destruct xs; [done|discriminate].
    - done.
  Qed.

  Local Ltac known_row := split; [done|discriminate].
  Local Ltac spare := apply room; [discriminate|done].

  (* Start with a single element and one owned root. Two selections
     retain their chosen operands, then a guard consumes the last free
     slot. All three calls use the installed CPython implementation. *)
  Theorem wp_fill or_client and_client guard truth size copy append appenv nb mp sq :
    fntbl_entry or_client (impl_client_object_or truth copy) -∗
    fntbl_entry and_client (impl_client_object_and truth copy) -∗
    fntbl_entry guard (impl_client_guarded_length truth size) -∗
    direct_entries env nb truth append -∗ append_entries appenv append -∗ promote_code copy -∗
    fields (test_targets nb mp sq) -∗ hold -∗ active one -∗
    WP call_pair or_client p p {{ a, ⌜a = val_of_loc p ∧ selected false one two⌝ ∗
      WP call_pair and_client p p {{ b, ⌜b = val_of_loc p ∧ selected true two three⌝ ∗
        WP call_ptr guard p {{ v, ⌜val_to_Z v ssize_t = Some 0 ∧ guarded true 0⌝ ∗
          fields (test_targets nb mp sq) ∗ hold ∗ hold ∗ hold ∗ active four }} }} }}.
  Proof.
    iIntros "Hor Hand Hguard #Htruth #Happend #Hcopy Hfields Hx Hw".
    iPoseProof (choose one [item] ltac:(known_row) ordinary eq_refl ltac:(spare)
      false or_client truth copy append appenv nb mp sq eq_refl
      with "Hor Htruth Happend Hcopy Hfields Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (a) "(%Ha & Hfields & Hx & Hfirst & Hw)".
    destruct Ha as (-> & _ & Ha). iSplit; first done.
    iPoseProof (choose two [item;x] ltac:(known_row) ordinary eq_refl ltac:(spare)
      true and_client truth copy append appenv nb mp sq eq_refl
      with "Hand Htruth Happend Hcopy Hfields Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (b) "(%Hb & Hfields & Hx & Hsecond & Hw)".
    destruct Hb as (-> & _ & Hb). iSplit; first done.
    iPoseProof (SpareGraph.wp_installed token γ η ptr outside resident reserve config profile
      (enabled true) callback payload exception effects three x h [item;x;x] env tables
      ltac:(known_row) ordinary eq_refl ltac:(spare)
      guard truth size append appenv nb mp sq eq_refl
      with "Hguard Htruth Happend Hfields Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hfields & Hx & Hw)".
    destruct Hv as (Hv & _ & Htrace). by iFrame.
  Qed.

  (* On the same initial row of length three, an inherited mapping
     and an overriding sequence slot yield the other guard answer. *)
  Theorem wp_last guard truth size helpers senv append appenv mp sq :
    fntbl_entry guard (impl_client_guarded_length truth size) -∗
    mapping_entries env mp truth helpers -∗
    route_code (ThroughSequence t (tables SequenceTable)) senv size -∗
    fntbl_entry (fn_loc sq) (impl_client_append_box_length append) -∗
    append_entries appenv append -∗ fields (mapping_targets mp (Some sq)) -∗
    hold -∗ active three -∗ WP call_ptr guard p {{ v,
      ⌜val_to_Z v ssize_t = Some 7 ∧ guarded false 7⌝ ∗
      fields (mapping_targets mp (Some sq)) ∗ hold ∗ active four }}.
  Proof.
    iIntros "Hguard Htruth Hsize Hfn Happend Hfields Hx Hw".
    iPoseProof (SpareGraph.wp_inherited token γ η ptr outside resident reserve config profile
      (enabled false) callback payload exception effects three x h [item;x;x] env tables
      ltac:(known_row) ordinary eq_refl ltac:(spare)
      guard truth size helpers senv append appenv mp sq eq_refl ltac:(discriminate)
      with "Hguard Htruth Hsize Hfn Happend Hfields Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hfields & Hx & Hw)".
    destruct Hv as (Hv & _ & Htrace). by iFrame.
  Qed.
End Calls.
