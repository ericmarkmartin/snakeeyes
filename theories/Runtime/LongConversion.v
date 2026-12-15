From Stdlib Require Import List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Integral LongLiteral.
Import ListNotations.
Local Open Scope Z_scope.

Record digit_info := DigitInfo {
  bits_per_digit : Z;
  sizeof_digit : Z;
  default_max_str_digits : Z;
  str_digits_check_threshold : Z
}.
Definition info_fields info :=
  [bits_per_digit info; sizeof_digit info; default_max_str_digits info;
   str_digits_check_threshold info].

Inductive problem :=
  | InvalidBase (base : Z)
  | LiteralError (original : text) (base : Z)
  | DigitLimit (limit count : Z).

Record long_model (W O E : Type) := {
  integers : integral_model W O E;
  layout_info : digit_info;
  info_view : W -> O -> option (list Z);
  make_info : effect W O E;
  maximum_digits : W -> Z;
  has_helper : bool;
  trusted_helper : W -> Prop;
  (* Computing the magnitude covers allocation and the optional Python
     helper. Its temporary stays internal until publication or rejection. *)
  compute_digits : literal -> effect W Z E;
  publish : literal -> Z -> effect W O E;
  fail : problem -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments integers {W O E} _.
Arguments layout_info {W O E} _.
Arguments info_view {W O E} _.
Arguments make_info {W O E} _.
Arguments maximum_digits {W O E} _.
Arguments has_helper {W O E} _.
Arguments trusted_helper {W O E} _.
Arguments compute_digits {W O E} _.
Arguments publish {W O E} _.
Arguments fail {W O E} _.
Arguments release {W O E} _.

Section LongConversion.
  Context {W O E : Type}.
  Variable model : long_model W O E.
  Let im := integers model.
  Local Notation result := (api_result O E).

  Definition get_info : effect W O E :=
    fun w out after => make_info model w out after /\
      match out with
      | Returned x => info_view model after x = Some (info_fields (layout_info model))
      | Raised _ => True
      end.

  Definition limited w := exceeds (str_digits_check_threshold (layout_info model))
                                  (maximum_digits model w).

  (* Large decimal conversions can invoke a replaced _pylong module.
     Its result must be an integer, but a numeric claim needs a fact
     about the helper used in that world. *)
  Definition faithful w lit :=
    uses_helper (has_helper model) lit = false \/ trusted_helper model w.

  Definition finish w lit n : effect W O E :=
    fun ready out after => publish model lit n ready out after /\
      match out with
      | Returned x => exists z, integer_payload im after x = Some z /\
          (faithful w lit -> z = signed lit n) /\
          (uses_helper (has_helper model) lit = false -> exact_integer im after x)
      | Raised _ => negative lit = true
      end.

  (* Syntax errors update *pend before constructing the error message.
     Invalid bases, the digit limit and computation failures leave it
     untouched. A failure while applying the sign still writes the end. *)
  Definition from_string input radix w (out : result) after (written : option nat) :=
    match parse radix input with
    | BadBase => written = None /\ reject (fail model (InvalidBase radix)) w out after
    | BadLiteral pos =>
        written = Some pos /\ reject (fail model (LiteralError input radix)) w out after
    | Parsed lit =>
        if limited w lit then
          written = None /\ reject (fail model (DigitLimit (maximum_digits model w) (count lit)))
            w out after
        else exists built ready, compute_digits model lit w built ready /\
          match built with
          | Raised e => written = None /\ out = Raised e /\ after = ready
          | Returned n =>
              written = Some (length input) /\ (faithful w lit -> n = magnitude lit) /\
              if rejects lit n then reject (fail model (LiteralError input 0)) ready out after
              else finish w lit n ready out after
          end
    end.

  Lemma written_bound input radix w out after pos :
    from_string input radix w out after (Some pos) -> (pos <= length input)%nat.
  Proof.
    unfold from_string. destruct (parse radix input) as [|stop|lit] eqn:Hparse.
    - intros [H _]. discriminate.
    - intros [H _]. injection H as ->. eapply syntax_offset. exact Hparse.
    - destruct (limited w lit); [intros [H _]; discriminate|].
      intros [[n|err] [ready [_ [H _]]]]; [injection H as ->; apply le_n|discriminate].
  Qed.

  Lemma parsed_integer input radix w x after written :
    from_string input radix w (Returned x) after written ->
    written = Some (length input) /\
    exists lit z, parse radix input = Parsed lit /\ limited w lit = false /\
      integer_payload im after x = Some z /\
      (faithful w lit -> evaluate radix input = Some z).
  Proof.
    unfold from_string, evaluate. destruct (parse radix input) as [|pos|lit].
    - intros [_ [e [H _]]]. discriminate.
    - intros [_ [e [H _]]]. discriminate.
    - destruct (limited w lit) eqn:Hlimited; [intros [_ [e [H _]]]; discriminate|].
      intros [[n|e] [ready [_ H]]]; [|destruct H as [_ [He _]]; discriminate].
      destruct H as [Hw [Hvalue H]]. split; [assumption|].
      destruct (rejects lit n) eqn:Hreject; [destruct H as [e [He _]]; discriminate|].
      destruct H as [_ [z [Hz [Hsigned _]]]]. exists lit, z.
      split; [reflexivity|]. split; [assumption|]. split; [assumption|].
      intros Hfaith. now rewrite <- (Hvalue Hfaith), Hreject, (Hsigned Hfaith).
  Qed.

  Lemma small_decimal input lit w x after written :
    parse 10 input = Parsed lit -> count lit <= 6000 ->
    from_string input 10 w (Returned x) after written ->
    exists z, evaluate 10 input = Some z /\ integer_payload im after x = Some z.
  Proof.
    intros Hparse Hcount H.
    destruct (parsed_integer _ _ _ _ _ _ H) as [_ [seen [z [Hs [_ [Hz Heval]]]]]].
    rewrite Hparse in Hs. injection Hs as <-. exists z. split; [apply Heval|assumption].
    left. unfold uses_helper. apply Z.ltb_ge in Hcount. now rewrite Hcount, andb_false_r.
  Qed.

  (* The pure result records an address. Authority to use a recovered
     pointer is a separate binding obligation. *)
  Definition from_pointer n := construct im MakeInt n.

  Variable half : Z.

  Definition as_pointer x : effect W Z E :=
    fun w => match integer_payload im w x with
    | None => reject (raise_integer im ExpectedInt) w
    | Some n =>
        if (-half <=? n) && (n <? 2 * half) then succeed (n mod (2 * half)) w
        else reject (raise_integer im OutsideRange) w
    end.

  Definition roundtrip n :=
    chain (from_pointer n) (fun x => cleanup (release model) x (as_pointer x)).

  Lemma known_pointer n x w out after :
    0 <= n < 2 * half -> integer_payload im w x = Some n ->
    as_pointer x w out after <-> out = Returned n /\ after = w.
  Proof.
    intros Hn Hx. unfold as_pointer. rewrite Hx.
    rewrite (proj2 (Z.leb_le (-half) n) ltac:(lia)), (proj2 (Z.ltb_lt n (2*half)) ltac:(lia)).
    rewrite Z.mod_small by lia. reflexivity.
  Qed.

  Lemma numeric_roundtrip n w out after :
    0 <= n < 2 * half -> roundtrip n w out after ->
    (exists e, out = Raised e /\ from_pointer n w (Raised e) after) \/
    (out = Returned n /\ exists x mid,
      from_pointer n w (Returned x) mid /\ release model x None mid after).
  Proof.
    intros Hn [[x|e] [mid [Hmake H]]].
    - right. destruct H as [ready [Hget Hrelease]].
      destruct (proj1 (known_pointer n x mid out ready Hn (proj2 (proj2 Hmake))) Hget) as [-> ->].
      split; [reflexivity|]. exists x,mid. auto.
    - left. destruct H as [-> ->]. exists e. auto.
  Qed.
End LongConversion.
