From Stdlib Require Import List ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Names Ssize Integer MethodDef
  DescriptorDefs MemberType Floating Integral.
Import ListNotations.
Local Open Scope Z_scope.

Record member_model (W B O D E : Type) := MemberModel {
  numbers : integral_model W O E;
  floating : floating_model W O E D;
  strings : name_model W O E;
  none : O;
  as_bool : O -> option bool;
  bool_exact : forall obj b, as_bool obj = Some b <-> obj = boolean numbers b;
  (* Successful conversion exposes the bytes and length, including
     embedded zeros. Any encoding exception is replaced by BadArgument. *)
  as_utf8 : O -> effect W text E;
  encoded : forall obj w bytes after, as_utf8 obj w (Returned bytes) after ->
    utf8_payload strings after obj bytes;
  replace_error : E -> W -> E -> W -> Prop;
  round_single : D -> D -> Prop;
  error : member_error -> member_def -> B -> W -> E -> W -> Prop;
  warn : warning -> member_def -> effect W unit E;
  view : W -> B -> member_def -> option (field O D);
  write : B -> member_def -> field O D -> option E -> W -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments numbers {W B O D E} _.
Arguments floating {W B O D E} _.
Arguments strings {W B O D E} _.
Arguments none {W B O D E} _.
Arguments as_bool {W B O D E} _.
Arguments bool_exact {W B O D E} _.
Arguments encoded {W B O D E} _.
Arguments as_utf8 {W B O D E} _.
Arguments replace_error {W B O D E} _.
Arguments round_single {W B O D E} _.
Arguments error {W B O D E} _.
Arguments warn {W B O D E} _.
Arguments view {W B O D E} _.
Arguments write {W B O D E} _.
Arguments release {W B O D E} _.

Section Members.
  Context {W B O D E : Type}.
  Variable m : member_model W B O D E.
  Variable base : B.
  Variable d : member_def.
  Local Notation im := (numbers m).
  Local Notation fm := (floating m).
  Local Notation fail why := (reject (error m why d base)).
  Local Notation here w := (view m w base d).

  Definition readable w :=
    relative d = true \/ exists v, here w = Some v /\ valid (layout d) v.

  Definition read_field (cell : field O D) : effect W O E :=
    match layout d, cell with
    | BoolField, Number n => construct im MakeBool n
    | Character, Number b => if b <? 128 then decode_name (strings m) Decode [b]
                             else fail InvalidCharacterByte
    | _, Number n => construct im MakeInt n
    | StringField _, BytesField (Some s) => decode_name (strings m) Decode s
    | StringField false, BytesField None | Reference false, ObjectField None
    | AlwaysNone, Unused => succeed (none m)
    | Reference true, ObjectField None => fail MissingValue
    | Reference _, ObjectField (Some obj) => succeed obj
    | RealField _, Real x => Floating.build fm (BoxFloat x)
    | _, _ => fail BadMember
    end.

  Definition get : effect W O E :=
    if relative d then fail RelativeOffset else
    fun w out after => exists cell, here w = Some cell /\ valid (layout d) cell /\
      read_field cell w out after.

  Definition commit cell err w after :=
    valid (layout d) cell /\ write m base d cell err w after /\ here after = Some cell.

  Definition save (cell : field O D) : effect W unit E :=
    fun w out after => out = Returned tt /\ commit cell None w after.

  (* Both a warning hook and a displaced object's finalizer can run
     user code. Only the intermediate world has the newly written value
     guaranteed. *)
  Definition warn_after cell why :=
    chain (save cell) (fun _ => warn m why d).

  Definition replace (new : option O) : effect W unit E :=
    fun w out after => exists old, here w = Some (ObjectField old) /\
      if match layout d, new, old with Reference true, None, None => true | _, _, _ => false end
      then fail MissingValue w out after else
      match old with
      | None => save (ObjectField new) w out after
      | Some x => cleanup (release m) x (save (ObjectField new)) w out after
      end.

  (* PyLong_AsSsize_t does not accept __index__ on non-integers. *)
  Definition to_ssize obj : effect W Z E :=
    fun w => match as_ssize long_max (integer_payload im w obj) with
    | Returned v => succeed (ssize_value v) w
    | Raised IntegerRequired => reject (raise_integer im ExpectedInt) w
    | Raised SsizeOverflow => reject (raise_integer im OutsideRange) w
    end.

  Definition to_long := narrow im CheckedSigned long_max.

  (* These conversions assign their return value before testing the
     exception indicator. A failed conversion stores the sentinel. *)
  Definition assigned {A} (convert : effect W A E) (encode : A -> field O D) (bad : A) :
      effect W unit E :=
    fun w out after => exists result mid, convert w result mid /\
      match result with
      | Returned value => save (encode value) mid out after
      | Raised e => out = Raised e /\ commit (encode bad) (Some e) mid after
      end.

  Definition store_small sign bits n :=
    let cell := Number (IntegerWidths.truncate sign bits n) in
    if fits sign bits n then save cell else warn_after cell Truncated.

  (* _PyNumber_Index is followed by a signed conversion for negative
     values and an unsigned one otherwise. The extracted integer is
     temporary and is gone before the store. *)
  Definition store_unsigned bits n :=
    let cell := Number (IntegerWidths.truncate false bits n) in
    if (n <? -(long_max+1)) || (ulong_max <? n) then
        reject (raise_integer im OutsideRange)
    else if n <? 0 then warn_after cell NegativeUnsigned
    else if fits false bits n then save cell else warn_after cell Truncated.

  Definition character obj : effect W unit E :=
    fun w out after => exists result mid, as_utf8 m obj w result mid /\
      match result with
      | Returned [b] => 0 <= b < 128 /\ save (Number b) mid out after
      | Returned _ => fail NeedChar mid out after
      | Raised e => reject (replace_error m e) mid out after
      end.

  Definition assign obj : effect W unit E :=
    match layout d with
    | BoolField =>
        match as_bool m obj with
        | Some b => save (Number (if b then 1 else 0))
        | None => fail NeedBool
        end
    | Small sign bits => chain (to_long obj) (store_small sign bits)
    | SignedWord flag => assigned (if flag then to_ssize obj else to_long obj) Number (-1)
    | UnsignedWord bits => chain (extract im CheckedSigned obj) (store_unsigned bits)
    | RealField false => assigned (as_double fm obj) Real (minus_one fm)
    | RealField true => chain (as_double fm obj) (fun x w out after =>
        exists rounded, round_single m x rounded /\ save (Real rounded) w out after)
    | Reference _ => replace (Some obj)
    | Character => character obj
    | StringField _ => fail FixedString
    | _ => fail BadMember
    end.

  Definition set (value : option O) : effect W unit E :=
    if relative d then fail RelativeOffset else
    if read_only d then fail ReadOnly else
    match value with
    | Some obj => assign obj
    | None => match layout d with
              | Reference _ => replace None
              | _ => fail CannotDelete
              end
    end.

  Definition set_get value := chain (set value) (fun _ => get).

  Lemma relative_first value :
    relative d = true -> get = fail RelativeOffset /\ set value = fail RelativeOffset.
  Proof. intros H. by rewrite /get /set H. Qed.

  Lemma readonly_first value :
    relative d = false -> read_only d = true -> set value = fail ReadOnly.
  Proof. intros Hrel Hro. by rewrite /set Hrel Hro. Qed.

  Lemma boolean_required obj w after :
    relative d = false -> read_only d = false -> layout d = BoolField ->
    set (Some obj) w (Returned tt) after ->
    exists b, obj = boolean im b /\ here after = Some (Number (if b then 1 else 0)).
  Proof.
    intros Hr Hro Hkind. rewrite /set Hr Hro /assign Hkind.
    destruct (as_bool m obj) as [b|] eqn:Hb; last by intros [e [[=] _]].
    intros [_ [_ [_ Hview]]]. exists b. split; last done. by apply bool_exact.
  Qed.

  Lemma single_byte obj w after :
    relative d = false -> read_only d = false -> layout d = Character ->
    set (Some obj) w (Returned tt) after ->
    exists b mid, 0 <= b < 128 /\ utf8_payload (strings m) mid obj [b] /\
      here after = Some (Number b).
  Proof.
    intros Hr Hro Hkind. rewrite /set Hr Hro /assign Hkind /character.
    intros [[bytes|e] [mid [Hutf Hsave]]]; last by destruct Hsave as [? [[=] _]].
    destruct bytes as [|b [|c tail]]; try by destruct Hsave as [? [[=] _]].
    destruct Hsave as [Hrange [_ [_ [_ Hview]]]]. exists b, mid.
    split; first done. split; last done. exact (encoded m obj w [b] mid Hutf).
  Qed.

  Lemma read_reference strict w x out after :
    relative d = false -> layout d = Reference strict -> here w = Some (ObjectField (Some x)) ->
    get w out after <-> out = Returned x /\ after = w.
  Proof.
    intros Hrel Hkind Hview. rewrite /get Hrel Hview Hkind.
    split.
    - intros [cell [Heq [_ H]]]. injection Heq as <-. rewrite /read_field Hkind in H. by destruct strict.
    - intros H. exists (ObjectField (Some x)). rewrite /read_field Hkind. by destruct strict.
  Qed.

  Lemma replaced_before_release strict w old value out after :
    relative d = false -> read_only d = false -> layout d = Reference strict ->
    here w = Some (ObjectField (Some old)) -> set value w out after ->
    out = Returned tt /\ exists mid, here mid = Some (ObjectField value) /\
      release m old None mid after.
  Proof.
    intros Hrel Hro Hkind Hview. rewrite /set Hrel Hro.
    destruct value; rewrite /assign Hkind /replace Hview; intros [old' [Heq H]];
      injection Heq as <-; rewrite Hkind in H; destruct strict;
      destruct H as [mid [[-> [_ [_ Hmid]]] Hrelease]]; split; try done; by exists mid.
  Qed.

  Lemma assigned_error {A} (convert : effect W A E) (encode : A -> field O D) bad w e after :
    assigned convert encode bad w (Raised e) after ->
    here after = Some (encode bad) /\ exists mid,
      convert w (Raised e) mid /\ commit (encode bad) (Some e) mid after.
  Proof.
    intros [[v|err] [mid [Hconv [Heq Hcommit]]]]; first discriminate.
    injection Heq as ->. split; [by destruct Hcommit as [_ [_ H]]|by exists mid].
  Qed.

  Lemma long_error obj w e after :
    relative d = false -> read_only d = false -> layout d = SignedWord false ->
    set (Some obj) w (Raised e) after ->
    here after = Some (Number (-1)) /\ exists mid,
      to_long obj w (Raised e) mid /\ commit (Number (-1)) (Some e) mid after.
  Proof.
    intros Hrel Hro Hkind. rewrite /set Hrel Hro /assign Hkind. apply assigned_error.
  Qed.

  Lemma long_success obj w after :
    relative d = false -> read_only d = false -> layout d = SignedWord false ->
    set (Some obj) w (Returned tt) after ->
    exists n mid, to_long obj w (Returned n) mid /\ here after = Some (Number n).
  Proof.
    intros Hrel Hro Hkind. rewrite /set Hrel Hro /assign Hkind /assigned.
    intros [[n|e] [mid [Hconv [Heq Hcommit]]]]; last discriminate.
    exists n, mid. by destruct Hcommit as [_ [_ H]].
  Qed.

  Lemma warned sign bits n w e after :
    fits sign bits n = false -> store_small sign bits n w (Raised e) after ->
    exists mid, here mid = Some (Number (IntegerWidths.truncate sign bits n)) /\
      warn m Truncated d mid (Raised e) after.
  Proof.
    intros Hfits. rewrite /store_small Hfits /warn_after chain_raised.
    intros [[[=] _]|[[] [mid [[_ [_ [_ Hmid]]] Herr]]]]. by exists mid.
  Qed.
End Members.
