From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Modules ImportCache CacheAccess.
From SnakeEyes.Iris Require Import Contract Loan LengthConversion OperatorPhase ScalarLoan
  OptionalPublication OptionalExport Realization CacheTable CacheInitialization CacheRetirement
  CacheConfirm ImportCache.

Section Operations.
  Context (Σ : gFunctors) (O E : Type).
  Local Notation result A := (api_result A E).
  Record operations := {
    retain_mapping : binding Σ unit O;
    in_dict : binding Σ (O * O) (result (option O));
    in_mapping : binding Σ (O * O) (result (option O));
    get_spec_field : binding Σ O (result (option O));
    get_flag_field : binding Σ O (result (option O));
    test_flag : binding Σ O (result bool);
    call_waiter : binding Σ O (result O);
    release_ref : binding Σ O unit;
    trim_frames : binding Σ E unit
  }.
End Operations.

Section Assembly.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ops : operations Σ O E.
  Local Notation capture := (retain_mapping _ _ _ ops).
  Local Notation direct := (in_dict _ _ _ ops).
  Local Notation fallback := (in_mapping _ _ _ ops).
  Local Notation spec := (get_spec_field _ _ _ ops).
  Local Notation flag := (get_flag_field _ _ _ ops).
  Local Notation test := (test_flag _ _ _ ops).
  Local Notation invoke := (call_waiter _ _ _ ops).
  Local Notation drop := (release_ref _ _ _ ops).
  Local Notation prune := (trim_frames _ _ _ ops).
  Local Notation fetch := (loan_operation runtime hold (accepted_ref hold)).
  Local Notation read := (read_table m runtime capture direct fallback drop).
  Local Notation init := (ensure spec flag test invoke drop).

  Definition downstream (outer : W -> option E -> iProp Σ) :=
    (loan_operation outer hold (accepted_ref hold) (spec_lookup m) spec ∗
     loan_operation outer hold (accepted_ref hold) (flag_lookup m) flag ∗
     loan_operation outer hold scalar (truth m) test ∗
     loan_operation outer hold hold (wait m) invoke ∗
     drop_value_spec outer hold (release_value (module_ops m)) drop ∗
     trim_spec m outer prune)%I.

  Definition open_primitives outer :=
    (enter_spec m runtime hold capture outer ∗ dict_open m runtime hold direct outer ∗
     mapping_open m runtime hold fallback outer ∗
     downstream outer)%I.

  Definition primitives := open_primitives runtime.

  Definition realizable_operations :=
    realizable capture ∧ realizable direct ∧ realizable fallback ∧
    realizable spec ∧ realizable flag ∧ realizable test ∧
    realizable invoke ∧ realizable drop ∧ realizable prune.

  Definition lookup := get_entry m read init drop prune.

  Lemma implement_open outer :
    open_primitives outer -∗ loan_operation outer hold (accepted_ref hold) (get_module m) lookup.
  Proof.
    iIntros "(Hcapture & Hdict & Hmapping & Hspec & Hflag & Htest & Hwait & #Hdrop & Htrim)".
    iApply (implement_get m outer hold read init drop prune
      with "[Hcapture Hdict Hmapping Hdrop] [Hspec Hflag Htest Hwait] Hdrop Htrim").
    - by iApply (implement_find_open with "Hcapture Hdict Hmapping Hdrop").
    - by iApply (implement_ensure with "Hspec Hflag Htest Hwait Hdrop").
  Qed.

  Lemma implement_lookup : primitives -∗ fetch (get_module m) lookup.
  Proof. apply implement_open. Qed.

  Lemma realize_lookup : realizable_operations -> realizable lookup.
  Proof.
    intros (Hkeep & Hdict & Hmapping & Hspec & Hflag & Htest & Hwait & Hdrop & Htrim).
    apply realize_get; [by apply realize_table|by apply realize_ensure|done|done].
  Qed.

  Context {H V : Type}.
  Variable receive owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable resolve : binding Σ H O.
  Variable publish : binding Σ (api_result (option O) E) V.
  Definition get := optional_export resolve lookup publish.

  (* The public strong-reference contract follows from the individual
     operations, independently of the caller's handle representation. *)
  Theorem export_get :
    loan_spec runtime receive hold resolve -∗
    optional_publication_spec runtime hold denotes owns publish -∗
    primitives -∗ get_spec m runtime receive owns denotes get.
  Proof.
    iIntros "Hresolve Hpublish Himpl".
    iApply (publish_optional_loan with "Hresolve [Himpl] Hpublish").
    by iApply implement_lookup.
  Qed.

  Lemma realize_get :
    realizable_operations -> realizable resolve -> realizable publish -> realizable get.
  Proof. intros Himpl Hr Hp. apply realize_export; [done|by apply realize_lookup|done]. Qed.
End Assembly.
