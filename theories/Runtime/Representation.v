From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs.
Import ListNotations.
Local Open Scope Z_scope.

(* Lowercase, zero-padded hexadecimal digits, most significant first. *)
Definition hex_digit n := if n <? 10 then 48 + n else 87 + n.
Fixpoint hex_digits (width : nat) (n : Z) : text :=
  match width with
  | O => []
  | S rest => hex_digits rest (n / 16) ++ [hex_digit (n mod 16)]
  end.

Definition escape_point n :=
  if n <? 128 then [n]
  else if n <? 256 then [92;120] ++ hex_digits 2 n
  else if n <? 65536 then [92;117] ++ hex_digits 4 n
  else [92;85] ++ hex_digits 8 n.

Definition escape_ascii := flat_map escape_point.
Definition ascii_range (n : Z) := 0 <= n < 128.

Lemma hex_ascii width n : Forall ascii_range (hex_digits width n).
Proof.
  revert n. induction width; intros n; simpl; [constructor|].
  apply Forall_app. split; [apply IHwidth|]. constructor; [|constructor].
  unfold ascii_range, hex_digit. pose proof (Z.mod_pos_bound n 16 ltac:(lia)) as Hmod.
  destruct (n mod 16 <? 10) eqn:H; [apply Z.ltb_lt in H|]; lia.
Qed.

Lemma escape_ascii_range s : valid_text s -> Forall ascii_range (escape_ascii s).
Proof.
  intros H. induction H as [|n xs Hn Hxs IH]; [constructor|].
  unfold escape_ascii in *. simpl. apply Forall_app. split; [|exact IH].
  unfold escape_point. destruct (n <? 128) eqn:H.
  - apply Z.ltb_lt in H. constructor; [unfold ascii_range, codepoint in *; lia|constructor].
  - destruct (n <? 256), (n <? 65536); apply Forall_app; split; try apply hex_ascii.
    all: repeat (apply Forall_cons; [unfold ascii_range; lia|]); constructor.
Qed.

Definition escape_byte quote c :=
  if (c =? quote) || (c =? 92) then [92;c]
  else if c =? 9 then [92;116] else if c =? 10 then [92;110] else if c =? 13 then [92;114]
  else if (c <? 32) || (127 <=? c) then [92;120] ++ hex_digits 2 c else [c].

Definition bytes_literal (smart : Z) (bytes : text) :=
  let quote := if negb (smart =? 0) && existsb (Z.eqb 39) bytes &&
                  negb (existsb (Z.eqb 34) bytes) then 34 else 39 in
  [98;quote] ++ flat_map (escape_byte quote) bytes ++ [quote].

Example escaped_snake : escape_ascii [128013] = [92;85;48;48;48;49;102;52;48;100].
Proof. reflexivity. Qed.
Example quote_and_nul : bytes_literal 1 [39;0] = [98;34;39;92;120;48;48;34].
Proof. reflexivity. Qed.

Inductive rendering := Repr | Str | Ascii | AsBytes.
Inductive render_method (O : Type) :=
| ReprSlot | DefaultRepr | StrSlot | BytesMethod | FormatMethod (spec : O).
Arguments ReprSlot {O}.
Arguments DefaultRepr {O}.
Arguments StrSlot {O}.
Arguments BytesMethod {O}.
Arguments FormatMethod {O} _.
Definition null_text : text := [60;78;85;76;76;62].

Record render_model (W O E : Type) := {
  codecs : codec_model W O E;
  check_signals : W -> api_result unit E -> W -> Prop;
  has_repr : W -> O -> bool;
  has_str : W -> O -> bool;
  exact_bytes : W -> O -> bool;
  exact_integer : W -> O -> bool;
  (* Includes entering/leaving recursion guards and releasing temporaries. *)
  invoke_method : render_method O -> O -> W -> api_result O E -> W -> Prop;
  wrong_result : render_method O -> O -> W -> E -> W -> Prop;
  (* None denotes an absent __bytes__ slot. Lookup itself may raise. *)
  try_bytes : O -> W -> api_result (option O) E -> W -> Prop;
  convert_buffer : buffer_kind -> O -> W -> api_result O E -> W -> Prop;
  ascii_copy : O -> text -> W -> api_result O E -> W -> Prop;
  empty_spec : O;
  empty_spec_valid : forall w, string_view (strings codecs) w empty_spec [];
  invalid_spec : O -> W -> E -> W -> Prop
}.
Arguments codecs {W O E} _.
Arguments check_signals {W O E} _.
Arguments has_repr {W O E} _.
Arguments has_str {W O E} _.
Arguments exact_bytes {W O E} _.
Arguments exact_integer {W O E} _.
Arguments invoke_method {W O E} _.
Arguments wrong_result {W O E} _.
Arguments try_bytes {W O E} _.
Arguments convert_buffer {W O E} _.
Arguments ascii_copy {W O E} _.
Arguments empty_spec {W O E} _.
Arguments invalid_spec {W O E} _.

Section Render.
  Context {W O E : Type}.
  Variable model : render_model W O E.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition expected (op : render_method O) w obj :=
    match op with
    | BytesMethod => exists bytes, buffer cm Bytes w obj = Some bytes
    | _ => exists s, string_view tm w obj s
    end.

  Inductive validate (op : render_method O) (obj : O) (w : W) : api_result O E -> W -> Prop :=
  | Valid : expected op w obj -> validate op obj w (Returned obj) w
  | Wrong e after : ~ expected op w obj -> wrong_result model op obj w e after ->
      validate op obj w (Raised e) after.

  Definition checked_call op x w out after :=
    exists raw mid, invoke_method model op x w raw mid /\
      match raw with
      | Raised e => out = Raised e /\ after = mid
      | Returned obj => validate op obj mid out after
      end.

  Definition with_signals (action : W -> api_result O E -> W -> Prop) w out after :=
    exists result mid, check_signals model w result mid /\
      match result with
      | Raised e => out = Raised e /\ after = mid
      | Returned _ => action mid out after
      end.

  Definition repr_body (arg : option O) w out after :=
    match arg with
    | None => build tm null_text w out after
    | Some x => checked_call (if has_repr model w x then ReprSlot else DefaultRepr) x w out after
    end.

  Definition repr_call arg := with_signals (repr_body arg).

  Definition str_body (arg : option O) w out after :=
    match arg with
    | None => build tm null_text w out after
    | Some x =>
        if exact_string tm w x then out = Returned x /\ after = w
        else if has_str model w x then checked_call StrSlot x w out after
        else repr_call arg w out after
    end.

  Definition ascii_result obj s mid out after :=
    if forallb (fun n => n <? 128) s then out = Returned obj /\ after = mid
    else ascii_copy model obj (escape_ascii s) mid out after /\
      match out with Returned y => string_view tm after y (escape_ascii s) | Raised _ => True end.

  Inductive ascii_call (arg : option O) (w : W) : api_result O E -> W -> Prop :=
  | ReprFailure e after : repr_call arg w (Raised e) after -> ascii_call arg w (Raised e) after
  | EscapeRepr obj s mid out after : repr_call arg w (Returned obj) mid ->
      string_view tm mid obj s -> ascii_result obj s mid out after -> ascii_call arg w out after.

  Definition buffer_from kind x w out after :=
    (if match kind with Bytes => exact_bytes model w x | ByteArray => false end
     then out = Returned x /\ after = w else convert_buffer model kind x w out after) /\
    match out with
    | Returned y => (exists data, buffer cm kind after y = Some data) /\
        (kind = Bytes -> exact_integer model w x = false)
    | Raised _ => True
    end.

  Lemma bytes_from_integer x w out after :
    exact_integer model w x = true -> buffer_from Bytes x w out after -> exists e, out = Raised e.
  Proof.
    intros Hx [_ Hr]. destruct out; [destruct Hr as [_ H]; specialize (H eq_refl); congruence|eauto].
  Qed.

  Definition bytes_body x w out after :=
    if exact_bytes model w x then out = Returned x /\ after = w
    else exists result mid, try_bytes model x w result mid /\
      match result with
      | Raised e => out = Raised e /\ after = mid
      | Returned None => buffer_from Bytes x mid out after
      | Returned (Some obj) => validate BytesMethod obj mid out after
      end.

  Definition render op arg w out after :=
    match op with
    | Repr => repr_call arg w out after
    | Str => with_signals (str_body arg) w out after
    | Ascii => ascii_call arg w out after
    | AsBytes => match arg with None => input_call cm (CopyBytes Bytes) null_text w out after
                               | Some x => bytes_body x w out after end
    end.

  Definition format_body x spec (s : text) w out after :=
    match s with
    | [] => if exact_string tm w x then out = Returned x /\ after = w
            else if exact_integer model w x then render Str (Some x) w out after
            else checked_call (FormatMethod spec) x w out after
    | _ => checked_call (FormatMethod spec) x w out after
    end.

  Definition format_call x (spec : option O) w out after :=
    match spec with
    | None => format_body x (empty_spec model) [] w out after
    | Some arg =>
        match payload tm w arg with
        | None => exists e, out = Raised e /\ invalid_spec model arg w e after
        | Some s => format_body x arg s w out after
        end
    end.

  Lemma ascii_success arg w y after :
    render Ascii arg w (Returned y) after ->
    exists s, string_view tm after y s /\ Forall ascii_range s.
  Proof.
    intros H. inversion H as [|obj s mid out final Hrepr [Hobj Hvalid] Hescape]; subst.
    unfold ascii_result in Hescape. destruct (forallb _ s) eqn:Hall.
    - destruct Hescape as [Heq ->]. inversion Heq; subst. exists s. split; [split; assumption|].
      apply Forall_forall. intros n Hin. apply forallb_forall with (x:=n) in Hall; [|exact Hin].
      apply Z.ltb_lt in Hall. apply Forall_forall with (x:=n) in Hvalid; [|exact Hin].
      unfold codepoint, ascii_range in *. lia.
    - exists (escape_ascii s). split; [apply Hescape|apply escape_ascii_range; assumption].
  Qed.

  Definition encode_ascii obj : effect W O E :=
    fun w out after => exists s, string_view tm w obj s /\ encode cm ASCII None obj s w out after.

  Variable release : O -> option E -> W -> W -> Prop.

  Definition ascii_bytes arg :=
    chain (render Ascii arg) (fun obj => cleanup release obj (encode_ascii obj)).

  (* The client holds a new reference to the encoding when it releases
     the temporary. A finalizer may change other parts of the world. *)
  Definition release_keeps_bytes :=
    forall obj s before encoded mid contents after,
      encode cm ASCII None obj s before (Returned encoded) mid ->
      buffer cm Bytes mid encoded = Some contents ->
      release obj None mid after ->
      buffer cm Bytes after encoded = Some contents.

  Lemma ascii_bytes_return arg w encoded after :
    release_keeps_bytes -> ascii_bytes arg w (Returned encoded) after ->
    exists obj mid contents,
      render Ascii arg w (Returned obj) mid /\ string_view tm mid obj contents /\
      Forall ascii_range contents /\ buffer cm Bytes after encoded = Some contents.
  Proof.
    intros Hstable H. apply chain_returned in H.
    destruct H as (obj & mid & Hrender & before & (s & Hs & Henc) & Hdrop).
    destruct (ascii_success _ _ _ _ Hrender) as (contents & Hview & Hrange).
    assert (s = contents) by (destruct Hs, Hview; congruence). subst s.
    destruct (proj2 Henc) as (bytes & Hbytes & Hmatches).
    assert (bytes = contents).
    { apply Hmatches. right. right. auto. }
    subst bytes. exists obj, mid, contents. split; [assumption|].
    split; [assumption|]. split; [assumption|]. eapply Hstable; eassumption.
  Qed.

  Lemma ascii_bytes_raised arg w e after :
    ascii_bytes arg w (Raised e) after <->
    render Ascii arg w (Raised e) after \/
    exists obj mid before,
      render Ascii arg w (Returned obj) mid /\
      encode_ascii obj mid (Raised e) before /\ release obj (Some e) before after.
  Proof.
    unfold ascii_bytes. rewrite chain_raised. split.
    - intros [H|[obj [mid [Hrender [before [Henc Hdrop]]]]]]; [left; exact H|].
      right. exists obj, mid, before. auto.
    - intros [H|[obj [mid [before [Hrender [Henc Hdrop]]]]]]; [left; exact H|].
      right. exists obj, mid. split; [assumption|]. exists before. auto.
  Qed.
End Render.
