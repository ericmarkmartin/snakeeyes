From Stdlib Require Import String ZArith Lia.
From stdpp Require Import gmap.
From iris.program_logic Require Import language adequacy.
From SnakeEyes.Runtime Require Import Objects Result Length.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Named NamedRuns NamedEvaluation.

Local Open Scope string_scope.

(* This boundary accepts a scalar result. Conversion of arbitrary
   Python objects by __index__ is outside this scalar profile. *)
Definition convert_scalar {Id} (limit : Z) (fault : Id) (out : outcome Id) :=
  match out with
  | Raised e => Raised e
  | Returned z => if Z.ltb z 0 then Raised fault else checked_length limit fault (Z.to_nat z)
  end.

Section Scalar.
  Context {Id : Type}.
  Variable limit : Z.
  Variable fault : Id.

  Lemma pack_natural n :
    convert_scalar limit fault (Returned (Z.of_nat n)) = checked_length limit fault n.
  Proof.
    rewrite /convert_scalar Nat2Z.id. destruct (Z.ltb (Z.of_nat n) 0) eqn:Hlt; last done.
    apply Z.ltb_lt in Hlt. lia.
  Qed.

  Lemma pack_checked n :
    convert_scalar limit fault (length_result (checked_length limit fault n)) =
      checked_length limit fault n.
  Proof.
    rewrite {1}/checked_length. destruct (decide _) as [Hfits|Hlarge].
    - apply pack_natural.
    - rewrite /checked_length. destruct (decide _); [contradiction|done].
  Qed.

  Lemma pack_invalid z :
    (z < 0 ∨ limit < z)%Z -> convert_scalar limit fault (Returned z) = Raised fault.
  Proof.
    intros Hbad. rewrite /convert_scalar. destruct (Z.ltb z 0) eqn:Hlt; first done.
    apply Z.ltb_ge in Hlt. rewrite /checked_length Z2Nat.id; last done.
    destruct (decide _); [lia|done].
  Qed.
End Scalar.

(* The body runs against primitive operations. Reading stored length
   delegates to the existing primitive slot. This keeps the
   implementation independent of the newly installed body. *)
Definition slot_code k : named string hook :=
  NCopy "alias" "self" (NCall InspectRecord "alias"
    (match k with StoredLength => NReturnLength "alias"
                | Override n => NReturnConstant (Z.of_nat n)
                | RaisingLength => NCall AbortCall "alias" (NReturnConstant 0) end)).

Section Slot.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation model := (sequence_model limit fault).
  Local Notation machine := (named_machine (Name := string) model).
  Local Notation body k x := (NamedFrame [("self",x)] [] (slot_code k)).
  Implicit Types (w : sequence_state Id) (k : length_slot) (x : Id).

  Definition raw_length k x w :=
    match k with
    | StoredLength => length_result (inspect_length limit fault w x)
    | Override n => Returned (Z.of_nat n)
    | RaisingLength => Raised fault
    end.

  Lemma slot_live w x k : effective_slot w x = Some k -> live (objects w) x.
  Proof.
    rewrite /effective_slot. destruct (objects w !! x) as [[record|]|] eqn:Hx;
      try discriminate. intros _. by exists record.
  Qed.

  Theorem slot_computes w x k :
    effective_slot w x = Some k ->
    computes model (body k x) (w,None) 3 (raw_length k x w) (w,pending_error (raw_length k x w)).
  Proof.
    intros Hslot. have Hlive := slot_live _ _ _ Hslot.
    eapply computes_copy with (x := x); first done.
    eapply computes_call with (x := x) (after := w); [done|done| |].
    - by intros r after [_ Hstep].
    - destruct k as [|n|]; [|apply computes_constant|].
      2: { eapply computes_raising_call with (x := x); done. }
      rewrite /raw_length. set (r := inspect_length limit fault w x).
      have -> : pending_error (length_result r) = pending_error r by destruct r.
      eapply computes_length with (x := x) (r := r); [done|by apply size_exact|].
      intros other after Hcall. by apply size_exact.
  Qed.

  Definition slot_trace k x w raw after n :=
    language.nsteps (Λ := machine) n ([body k x],(w,None)) []
      ([NamedFinished raw],(after,pending_error raw)).

  Definition invoke_body k x w out after :=
    ∃ raw n, slot_trace k x w raw after n ∧ out = convert_scalar limit fault raw.

  Lemma convert_slot w x k :
    effective_slot w x = Some k ->
    convert_scalar limit fault (raw_length k x w) = slot_result limit fault k x w.
  Proof.
    intros Hslot. destruct k as [|n|]; [|apply pack_natural|done].
    rewrite /raw_length /inspect_length Hslot /slot_result.
    destruct (SequenceStorage.payloads _ !! x) as [[header [family slots|family items]]|];
      try done. apply pack_checked.
  Qed.

  Theorem invoke_body_exact k x w out after :
    effective_slot w x = Some k ->
    (invoke_body k x w out after <->
      out = slot_result limit fault k x w ∧ after = w).
  Proof.
    intros Hslot. have Hrun := slot_computes _ _ _ Hslot.
    rewrite -(convert_slot _ _ _ Hslot). split.
    - intros (raw & n & Htrace & ->).
      destruct (computes_result _ _ _ _ _ _ _ _ _ Hrun Htrace) as [-> [= ->]]. done.
    - intros [-> ->]. exists (raw_length k x w), 3. split; [exact (proj1 Hrun)|done].
  Qed.
End Slot.
