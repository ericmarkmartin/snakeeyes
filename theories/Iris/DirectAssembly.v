From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheAccess.
From SnakeEyes.Iris Require Import Contract Loan LengthConversion OperatorPhase ScalarLoan
  OptionalPublication OptionalExport Realization CacheTable CacheInitialization CacheRetirement
  CacheConfirm ImportCache SuccessLoan ImportReview ImportLoad ImportAcquire DirectImport.
From SnakeEyes.Runtime Require Import RelativeNames ImportLevel DirectImport.
From SnakeEyes.Iris Require Import CacheAssembly.

Section Assembly.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : importer W O P E.
  Local Notation reg := (registry (resolution m)).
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
  Local Notation read := (read_table reg runtime capture direct fallback drop).
  Local Notation init := (ensure spec flag test invoke drop).

  Variable copy : binding Σ O (api_result O E).
  Variable announce : binding Σ O (api_result unit E).
  Variable loader : binding Σ O (api_result O E).
  Local Notation inspect := (review_entry m read init drop prune).
  Local Notation load := (load_entry announce loader drop).
  Definition acquire := acquire_entry m read inspect load drop.
  Definition execute := direct_entry copy acquire drop prune.

  (* This cut exposes both temporary roots before copying a result
     or invoking the final cleanup. Clients can observe that state
     separately, even when the two identities coincide. *)
  Theorem assemble_acquire (outer : W -> option E -> iProp Σ) :
    open_primitives reg runtime hold ops outer -∗
    loan_operation outer hold scalar (audit m) announce -∗
    loan_operation outer hold hold (find_and_load m) loader -∗
    success_loan outer hold (λ key x,hold key ∗ hold x)%I (obtain m) acquire ∗
    drop_value_spec outer hold (release_value (module_ops reg)) drop ∗ trim_spec reg outer prune.
  Proof.
    iIntros "(Hcapture & Hdict & Hmapping & #Hspec & #Hflag & #Htest & #Hwait & #Hdrop & #Htrim)
      #Hannounce #Hloader".
    iPoseProof (implement_find_open reg runtime hold capture direct fallback drop outer
      with "Hcapture Hdict Hmapping Hdrop") as "#Hread".
    iFrame "Hdrop Htrim".
    iApply (implement_acquire m outer hold read inspect load drop with "Hread [] [] Hdrop").
    - iApply (implement_review m outer hold read init drop prune
        with "Hread [] Hdrop Htrim").
      by iApply (implement_ensure with "Hspec Hflag Htest Hwait Hdrop").
    - by iApply (implement_load with "Hannounce Hloader Hdrop").
  Qed.

  (* A direct import uses the same low-level table operations as
     PyImport_GetModule. A failed recheck propagates after both releases.
     No hypothesis about the identity of successive captures is needed. *)
  Theorem implement_execute_with (retain : O -> effect W O E) (outer : W -> option E -> iProp Σ) :
    open_primitives reg runtime hold ops outer -∗
    loan_operation outer hold hold retain copy -∗
    loan_operation outer hold scalar (audit m) announce -∗
    loan_operation outer hold hold (find_and_load m) loader -∗
    loan_operation outer hold hold (with_copy m retain) execute.
  Proof.
    iIntros "Hopen Hcopy Hannounce Hloader".
    iDestruct (assemble_acquire outer with "Hopen Hannounce Hloader") as "(Hacquire & Hd & Hp)".
    iApply (implement_direct_with m outer hold copy acquire drop prune retain
      with "Hcopy Hacquire Hd Hp").
  Qed.

  Theorem implement_execute (outer : W -> option E -> iProp Σ) :
    open_primitives reg runtime hold ops outer -∗
    loan_operation outer hold hold succeed copy -∗
    loan_operation outer hold scalar (audit m) announce -∗
    loan_operation outer hold hold (find_and_load m) loader -∗
    loan_operation outer hold hold (direct_step m) execute.
  Proof. apply (implement_execute_with succeed). Qed.

  Lemma realize_assembly :
    realizable_operations ops -> realizable announce -> realizable loader -> realizable acquire.
  Proof.
    intros (Hkeep & Hdict & Hmapping & Hspec & Hflag & Htest & Hwait & Hdrop & Htrim)
      Hannounce Hloader.
    have Hread : realizable read by apply realize_table.
    have Hinit : realizable init by apply realize_ensure.
    have Hreview : realizable inspect by apply realize_review.
    have Hload : realizable load by apply realize_load.
    by apply realize_acquire.
  Qed.

  Lemma realize_execute :
    realizable_operations ops -> realizable copy -> realizable announce ->
    realizable loader -> realizable execute.
  Proof.
    intros Hops Hcopy Hannounce Hloader.
    have Hacquire := realize_assembly Hops Hannounce Hloader.
    destruct Hops as (_ & _ & _ & _ & _ & _ & _ & Hdrop & Htrim).
    by apply realize_direct.
  Qed.
End Assembly.
