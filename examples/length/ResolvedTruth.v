From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Truth Indexed
  SequenceStorage GraphCollection GraphSigned GraphSize GraphTruth ResolvedTruth.
From SnakeEyes.Iris Require Import Contract Truth ResolvedTruth.
From SnakeEyes.CAPI Require Import Unary Size Truth.
From SnakeEyes.CPython Require Import TruthCode TruthOps TruthDispatch Truth SizeDispatch Size.

Local Notation maximum := (max_int ssize_t).

(* The same address table supplies length handlers for truth and
   size. The selected method determines the code address. *)
Definition boolean_code (method : addr) (t : target) : (bool + addr)%type :=
  match t with
  | inl (GraphTruth.Immediate b) => inl b
  | _ => inr method
  end.

Definition length_code (method : size_slot -> addr) (t : target) : addr :=
  match t with inr s => method s | inl _ => method SequenceMethod end.

Section Link.
  Context `{Countable Id, !refinedcG Σ}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Variable sq : sequence_model state Id Id maximum.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state (length_value maximum) Id.
  Variable singleton : Id -> option bool.
  Variable has_bool : state -> Id -> bool.
  Variable invoke_bool : Id -> effect state bool Id.
  Local Notation sequence := (GraphSize.sequence cfg maximum sq).
  Local Notation mapping := (GraphSize.mapping cfg has_mapping).
  Local Notation lookup := (GraphSize.lookup cfg maximum sq has_mapping).
  Local Notation invoke := (GraphSize.invoke cfg maximum sq mapping_count).

  Variable bool_code : addr.
  Variable size_code : size_slot -> addr.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation resolved := (ResolvedTruth.slots cfg maximum sq has_mapping singleton has_bool).
  Local Notation effective := (GraphTruth.slots cfg maximum sq has_mapping singleton has_bool).
  Local Notation test := (GraphTruth.predicate invoke_bool).
  Local Notation measure := (GraphTruth.measure cfg maximum sq has_mapping mapping_count).
  Local Notation tests := (Truth.bool_handler (E:=Id) (boolean_code bool_code)).
  Local Notation lengths := (Truth.len_handler (E:=Id) (length_code size_code)).

  Definition suites k := match k with SeqMethods => sequence | MapMethods => mapping end.

  Definition diagnostic_failure (_ : diagnostic) := unavailable cfg ObjectSize.

  Definition tables :=
    truth_heap resolved (boolean_code bool_code) (length_code size_code) runtime receiver.

  Definition predicate :=
    ResolvedTruth.predicate_call cfg maximum sq has_mapping singleton has_bool
      invoke_bool runtime receiver tests.

  Definition length_entries := Size.length_slots suites size_code invoke runtime receiver.

  Definition requirements :=
    Size.dependencies suites size_code diagnostic_failure invoke runtime receiver.

  Lemma share_methods :
    length_entries -∗
    ResolvedTruth.size_slots cfg maximum sq has_mapping mapping_count runtime receiver lengths.
  Proof.
    iIntros "#Hslots !>" (protocol s Hsuite). destruct protocol.
    - exfalso. by apply Hsuite.
    - iPoseProof ("Hslots" $! SeqMethods s) as "H". iExact "H".
    - iPoseProof ("Hslots" $! MapMethods s) as "H". iExact "H".
  Qed.

  Lemma export_truth tenv op api entry :
    tables tenv -∗ predicate -∗ length_entries -∗
    fntbl_entry api (truth_body tenv) -∗
    fntbl_entry (type_api tenv) TruthCode.impl_Py_TYPE -∗
    truth_export op api entry -∗
    truth_spec effective test measure runtime receiver op entry.
  Proof.
    iIntros "Htables Hbool Hslots Hapi Htype Hexport".
    rewrite truth_spec_equiv -(ResolvedTruth.equivalent cfg maximum sq has_mapping
      mapping_count singleton has_bool invoke_bool).
    rewrite -truth_spec_equiv.
    iApply (wp_truth_export resolved (boolean_code bool_code) (length_code size_code)
      _ _ runtime receiver tenv op api entry with "Htables [Hbool Hslots] Hapi Htype Hexport").
    iSplitL "Hbool".
    - iApply (ResolvedTruth.boolean_handlers _ _ _ _ _ _ _ runtime receiver tests
        ltac:(intros; done) with "Hbool").
    - iApply (ResolvedTruth.length_handlers _ _ _ _ _ _ _ runtime receiver lengths
        with "[Hslots]").
      by iApply share_methods.
  Qed.

  Lemma export_size senv protocol alias api entry :
    requirements senv -∗ exports protocol alias senv api entry -∗
    size_spec (lookup protocol) (unavailable cfg protocol) invoke runtime receiver entry.
  Proof.
    iIntros "Hdeps Hfn".
    destruct protocol; by iApply (wp_size_export suites size_code diagnostic_failure invoke
      runtime receiver _ alias senv api entry with "Hdeps Hfn").
  Qed.
End Link.
