From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Mutation SequenceStorage Result
  Length Truth.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Truth.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSizeLoan
  SizeDispatch TruthCode TruthOps TruthDispatch ListCells ListAppend ListSlots ListSelfAppend.
From SnakeEyes.Examples.Length Require Import Code Proof PairedDispatch TruthFields
  TruthCallback TruthMapping.
Local Open Scope Z_scope.

(* The list runtime owns the receiver header and the size field. Keep
   the class tables and singleton information outside that runtime. *)
Definition metadata `{!refinedcG Σ} env t tables targets : iProp Σ :=
  (truth_members t tables targets BooleanTable ∗ truth_members t tables targets MappingTable ∗
   truth_members t tables targets SequenceTable ∗ singleton_headers env)%I.

Section Calls.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Variable effects : sequence_effects Id loc.
  Variable w : sequence_world Id.
  Variable x : Id.
  Variable h : sequence_header Id.
  Variable xs : list Id.
  Variable env : truth_symbols.
  Variable tables : table_kind -> loc.
  Local Notation p := (ptr x).
  Local Notation t := (ptr (sequence_class h)).
  Local Notation n := (Z.of_nat (length xs)).
  Local Notation path := (ThroughSequence t (tables SequenceTable)).
  Local Notation after := (put_payload w x h (Published ListPayload (xs ++ [x]))).
  Local Notation did_append := (append_call (storage_arrays effects) x xs w x (Returned tt) after).
  Local Notation fields := (metadata env t tables).
  Local Notation borrow := (borrow_length token γ η ptr outside resident reserve w x h xs None).
  Local Notation perform :=
    (wp_reappend token γ η ptr outside resident reserve effects).
  Hypothesis row : payloads w !! x = Some (h, Published ListPayload xs).
  Hypothesis ordinary : ordinary_pointer env p.
  Hypothesis spare : forall base cap,
    list_slots token base (ptr <$> xs) cap -∗ ⌜n < cap⌝.

  (* Enter PyObject_IsTrue, select nb_bool, run the generated
     status method and dispatch PyList_Append on two aliases. *)
  Lemma run_status {E} api append appenv nb mp sq :
    direct_entries env nb api append -∗ append_entries appenv append -∗
    fields (test_targets nb mp sq) -∗ runtime w None -∗
    run (truth_binding (Exception:=E) IsTrue api) p (λ r,
      ⌜r = Returned false⌝ ∗ ⌜did_append⌝ ∗
      fields (test_targets nb mp sq) ∗ runtime after None)%I.
  Proof.
    iIntros "(Hapi & Htype & Hfn) Happend Hfields Hw".
    iDestruct (borrow row with "Hw") as "(_ & Hobj & Hn & Hclose)".
    iApply (wp_truth_direct env p t tables (test_targets nb mp sq) api emp
      with "Hapi Htype [$Hobj $Hfields] [] [Hn Hclose Hfn Happend]"); first done.
    iIntros "[Hobj Hfields] _".
    rewrite (select_test env p nb mp sq ordinary) /follow.
    iPoseProof ("Hclose" with "Hobj Hn") as "Hw".
    iApply (wp_client_append_box_truth with "Hfn").
    iPoseProof (perform append appenv x w h xs row spare with "Happend Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & %Hdone & Hw)".
    iExists (Returned false). by iFrame.
  Qed.

  (* With no nb_bool the first read goes to mp_length. The second
     dispatch uses sq_length and may mutate the very row just read. *)
  Lemma inherited_guard client truth size helpers senv append appenv mp sq :
    xs <> [] ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    mapping_entries env mp truth helpers -∗ route_code path senv size -∗
    fntbl_entry (fn_loc sq) (impl_client_append_box_length append) -∗
    append_entries appenv append -∗ fields (mapping_targets mp (Some sq)) -∗
    runtime w None -∗ WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some 7⌝ ∗ ⌜did_append⌝ ∗
      fields (mapping_targets mp (Some sq)) ∗ runtime after None }}.
  Proof.
    iIntros (Hnonempty) "Hclient Htruth Hsize Hfn Happend Hfields Hw".
    iDestruct (borrow row with "Hw") as "(%Hbound & Hobj & Hn & Hclose)".
    iApply (wp_guard_from_count env p t tables mp (Some sq) ordinary
      client truth size helpers n _ Hbound with "Hclient Htruth [$Hobj $Hfields] Hn").
    iIntros "Hfields Hn".
    have Hpositive : Z.eqb n 0 = false.
    { apply Z.eqb_neq. destruct xs; [done|simpl; lia]. }
    rewrite Hpositive.
    iEval (rewrite (split_sequence_target env p t tables _ sq eq_refl)) in "Hfields".
    iDestruct "Hfields" as "[Hview Hother]".
    iApply (wp_routed_size path senv size p sq with "Hsize Hview").
    iIntros "[Hobj Hseq]".
    iPoseProof ("Hclose" with "Hobj Hn") as "Hw".
    iApply (wp_client_append_box_length with "Hfn").
    iPoseProof (perform append appenv x w h xs row spare with "Happend Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & %Hdone & Hw)".
    iLeft. iSplit; first done. iSplit; first by iPureIntro; exists 7.
    iDestruct "Hother" as "(Hnb & Hmp & Hsingle)". by iFrame.
  Qed.

  Lemma status_guard client truth size append appenv nb mp sq :
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    direct_entries env nb truth append -∗ append_entries appenv append -∗
    fields (test_targets nb mp sq) -∗ runtime w None -∗
    WP call_ptr client p {{ v,
      ⌜val_to_Z v ssize_t = Some 0⌝ ∗ ⌜did_append⌝ ∗
      fields (test_targets nb mp sq) ∗ runtime after None }}.
  Proof.
    iIntros "Hclient Htruth Happend Hfields Hw".
    iPoseProof (run_status (E:=Id) with "Htruth Happend Hfields Hw") as "H".
    iApply (wp_client_guarded_length with "Hclient").
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "(-> & %Hdone & Hfields & Hw)".
    iExists 0. iSplit; first done. iLeft. iSplit; first by iLeft.
    iIntros (u Hu). by iFrame.
  Qed.

  (* An empty mapping bypasses both the size call and append. *)
  Lemma empty_guard client truth size helpers mp sq :
    xs = [] ->
    fntbl_entry client (impl_client_guarded_length truth size) -∗
    mapping_entries env mp truth helpers -∗
    fields (mapping_targets mp sq) -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some 0⌝ ∗
      fields (mapping_targets mp sq) ∗ runtime w None }}.
  Proof.
    iIntros (Hempty) "Hclient Htruth Hfields Hw".
    iDestruct (borrow row with "Hw") as "(%Hbound & Hobj & Hn & Hclose)".
    iApply (wp_guard_from_count env p t tables mp sq ordinary
      client truth size helpers n _ Hbound with "Hclient Htruth [$Hobj $Hfields] Hn").
    iIntros "[Hobj Hfields] Hn".
    have Hz : Z.eqb n 0 = true by rewrite Hempty.
    rewrite Hz. iIntros (v Hv). iFrame. iSplit; first done.
    by iApply ("Hclose" with "Hobj Hn").
  Qed.
End Calls.
