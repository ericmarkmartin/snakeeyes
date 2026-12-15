From Stdlib Require Import String List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata Floating DoubleText.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive problem (O : Type) :=
  | BadNumber (input : text)
  | OutOfRange (exception : O) (input : text)
  | ParseAllocation | BadFormat | DigitsAllocation | OutputAllocation.
Arguments BadNumber {O} _.
Arguments OutOfRange {O} _ _.
Arguments ParseAllocation {O}.
Arguments BadFormat {O}.
Arguments DigitsAllocation {O}.
Arguments OutputAllocation {O}.

(* Values and rounding are opaque. Both directions share the same
   classifier, including signed infinities and signed NaNs. *)
Record conversion (W O E D : Type) := {
  floats : floating_model W O E D;
  classify : D -> classification;
  infinity : bool -> D;
  nan : bool -> D;
  infinity_kind : forall neg, classify (infinity neg) = Infinity neg;
  nan_kind : forall neg, classify (nan neg) = NotANumber neg;
  rounded : text -> D;
  rounded_kind : forall raw, classify (rounded raw) = Finite \/
      exists neg, rounded raw = infinity neg;
  rounded_sentinel : rounded (ascii "-1") = minus_one floats;
  sentinel_kind : classify (minus_one floats) = Finite;
  generate : D -> rounding -> digits;
  generated : forall d r opts, supported r -> normalize r = Some opts -> classify d = Finite ->
      valid_digits opts (generate d (round_mode opts));
  exception_class : W -> O -> Prop;
  report : problem O -> W -> E -> W -> Prop
}.
Arguments floats {W O E D} _.
Arguments classify {W O E D} _.
Arguments infinity {W O E D} _.
Arguments nan {W O E D} _.
Arguments infinity_kind {W O E D} _.
Arguments nan_kind {W O E D} _.
Arguments rounded {W O E D} _.
Arguments rounded_kind {W O E D} _.
Arguments rounded_sentinel {W O E D} _.
Arguments sentinel_kind {W O E D} _.
Arguments generate {W O E D} _.
Arguments generated {W O E D} _.
Arguments exception_class {W O E D} _.
Arguments report {W O E D} _.

Section Conversion.
  Context {W O E D : Type}.
  Variable m : conversion W O E D.

  Definition valid_exception w exc :=
    match exc with None => True | Some cls => exception_class m w cls end.

  (* The whole-string syntax check has priority over the optional
     overflow exception, even for an overflowing decimal prefix. *)
  Definition convert (prefix : bool) exc (s : text) : effect W D E :=
    let t := scan_input s in
    if prefix || Nat.eqb (consumed t) (length s) then
      match form t with
      | Invalid => reject (report m (BadNumber s))
      | Inf neg => succeed (infinity m neg)
      | NaN neg => succeed (nan m neg)
      | Decimal =>
          let d := rounded m (firstn (consumed t) s) in
          match classify m d, exc with
          | Infinity _, Some cls => reject (report m (OutOfRange cls s))
          | _, _ => succeed d
          end
      end
    else reject (report m (BadNumber s)).

  (* An allocation failure in the numeric backend rewinds the cursor.
     It happens before checking the trailing input. *)
  Definition parse prefix exc s w (out : api_result D E) pos after :=
    (form (scan_input s) = Decimal /\ pos = 0%nat /\
      reject (report m ParseAllocation) w out after) \/
    (pos = consumed (scan_input s) /\ convert prefix exc s w out after).

  Lemma end_in_bounds prefix exc s w out pos after :
    parse prefix exc s w out pos after -> (pos <= length s)%nat.
  Proof. intros [[_ [-> _]]|[-> _]]; [lia|apply consumed_bound]. Qed.

  Lemma whole_success exc s w d pos after :
    parse false exc s w (Returned d) pos after -> pos = length s.
  Proof.
    intros [[_ [_ [e [H _]]]]|[-> H]]; [discriminate|].
    unfold convert in H. simpl in H.
    destruct (Nat.eqb (consumed (scan_input s)) (length s)) eqn:Heq.
    - apply Nat.eqb_eq. assumption.
    - destruct H as [e [H _]]. discriminate.
  Qed.

  Lemma invalid_input prefix exc s w out pos after :
    form (scan_input s) = Invalid -> parse prefix exc s w out pos after ->
    pos = 0%nat /\ reject (report m (BadNumber s)) w out after.
  Proof.
    intros Hbad [[H _]|[-> H]]; [congruence|].
    split; [apply invalid_start; assumption|].
    unfold convert in H. rewrite Hbad in H. destruct (_ || _) in H; assumption.
  Qed.

  Lemma minus_one_ok prefix exc w :
    parse prefix exc (ascii "-1") w (Returned (minus_one (floats m))) 2%nat w.
  Proof.
    right. split; [reflexivity|].
    unfold convert. change (scan_input (ascii "-1")) with (Scan Decimal 2).
    change (length (ascii "-1")) with 2%nat.
    destruct prefix; cbn [consumed form orb Nat.eqb]; rewrite rounded_sentinel, sentinel_kind;
      split; reflexivity.
  Qed.

  Lemma overflow_prefix cls s w e pos after neg :
    form (scan_input s) = Decimal ->
    classify m (rounded m (firstn (consumed (scan_input s)) s)) = Infinity neg ->
    parse true (Some cls) s w (Raised e) pos after ->
    (pos = 0%nat /\ report m ParseAllocation w e after) \/
    (pos = consumed (scan_input s) /\ report m (OutOfRange cls s) w e after).
  Proof.
    intros Hkind Hover [[_ [-> [err [Heq H]]]]|[-> H]].
    - injection Heq as ->. auto.
    - unfold convert in H. rewrite Hkind, Hover in H. simpl in H.
      destruct H as [err [Heq H]]. injection Heq as ->. auto.
  Qed.

  Definition spelling opts d :=
    render opts (classify m d) (generate m d (round_mode opts)).

  Definition tag d := type_number (classify m d).
  Definition early_tag d :=
    match classify m d with Finite => Some 0 | _ => None end.

  (* The finite classifier is stored before the output allocation.
     For special values the allocation precedes the store. *)
  Inductive format (r : request) (d : D) (w : W) :
      api_result text E -> option Z -> W -> Prop :=
  | InvalidFormat e after : normalize r = None ->
      report m BadFormat w e after -> format r d w (Raised e) None after
  | NoDigits opts e after : normalize r = Some opts ->
      report m DigitsAllocation w e after -> format r d w (Raised e) None after
  | NoOutput opts e after : normalize r = Some opts ->
      report m OutputAllocation w e after -> format r d w (Raised e) (early_tag d) after
  | Formatted opts : normalize r = Some opts ->
      format r d w (Returned (spelling opts d)) (Some (tag d)) w.

  Lemma format_ok r d w s written after :
    format r d w (Returned s) written after ->
    written = Some (tag d) /\ after = w /\
    exists opts, normalize r = Some opts /\ s = spelling opts d.
  Proof. intros H. inversion H; subst. eauto. Qed.

  Lemma format_failed r d w e written after :
    format r d w (Raised e) written after ->
    written = None \/ classify m d = Finite /\ written = Some 0.
  Proof.
    intros H. inversion H; subst; auto.
    unfold early_tag. destruct (classify m d); auto.
  Qed.
End Conversion.

Definition result_text {E} (out : api_result text E) :=
  match out with Returned s => Some s | Raised _ => None end.
