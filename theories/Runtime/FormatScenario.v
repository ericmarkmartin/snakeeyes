From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace RetryOnce Text Codecs Calls
  Representation FormatSyntax FormatFields Writer UnicodeFormat WriterTrace.
Local Open Scope Z_scope.

(* The same object occupies both argument slots. Its first repr changes
   state and raises. On the next attempt repr returns a string whose
   release must precede str. The latter checks this order itself. *)
Inductive obj := Receiver | Transient | Tail | Joined | Empty.
Inductive error := Lookup | Allocation | Early.
Inductive event := EnterRepr | EnterStr | Drop (err : option error) | Abort (e : error) | Clear.
Definition world := list event.
Definition enter (w : world) (e : event) := w ++ [e].

Definition text_ops : text_model world obj error := {|
  payload := λ _ x, match x with
    | Transient => Some [82] | Tail => Some [83] | Joined => Some [82;58;83]
    | Empty => Some [] | Receiver => None end;
  exact_string := λ _ x, match x with Empty | Joined | Tail => true | _ => false end;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ s w out after,
    out = (if bool_decide (s = [82;58;83]) then Returned Joined else Raised Early) ∧ after = w;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false; xid_continue := λ _, false
|}.

Definition codec_ops : codec_model world obj error := {|
  Codecs.strings := text_ops;
  buffer := λ _ _ _, None; strict_handler := λ _ _ _, False;
  encode_effect := λ _ _ _ _ _ _, False; decode_effect := λ _ _ _ _ _ _, False;
  copy_effect := λ _ _ _ _ _, False
|}.

Definition invoke (slot : render_method obj) (x : obj) (w : world)
    (out : api_result obj error) (after : world) :=
  match slot,x with
  | ReprSlot,Receiver =>
      out = (match w with [] => Raised Lookup | _ => Returned Transient end) ∧
      after = enter w EnterRepr
  | StrSlot,Receiver =>
      out = (match rev w with Drop None :: _ => Returned Tail | _ => Raised Early end) ∧
      after = enter w EnterStr
  | _,_ => out = Raised Early ∧ after = w
  end.

Definition methods : render_model world obj error := {|
  codecs := codec_ops;
  check_signals := λ w out after, out = Returned tt ∧ after = w;
  has_repr := λ _ _, true; has_str := λ _ _, true;
  exact_bytes := λ _ _, false; exact_integer := λ _ _, false;
  invoke_method := invoke; wrong_result := λ _ _ _ _ _, False;
  try_bytes := λ _ _ _ _, False; convert_buffer := λ _ _ _ _ _, False;
  ascii_copy := λ _ _ _ _ _, False;
  empty_spec := Empty; empty_spec_valid := ltac:(intros; split; [done|constructor]);
  invalid_spec := λ _ _ _ _, False
|}.

Definition dismiss (_ : error) w after := after = enter w Clear.
Definition after_first := [EnterRepr;Abort Lookup].
Definition retry := after_first ++ [Clear].
Definition after_repr := enter retry EnterRepr.
Definition after_drop := enter after_repr (Drop None).
Definition success := enter after_drop EnterStr.
Definition failed_copy := enter (enter after_repr (Drop (Some Allocation))) (Abort Allocation).

Section Trace.
  Context {P : Type}.
  Variable types : call_model world obj error.
  Variable address : P -> text.
  Variable fail_write : bool.

  (* Parameters for type operations and addresses are immaterial for
     this format. A failed write still owns the temporary until drop. *)
  Definition model : UnicodeFormat.model world obj P error := {|
    display_ops := methods; UnicodeFormat.types := types; UnicodeFormat.address := address;
    qualified_colon := λ _ _ _ _, False; invalid_type := λ _ _ _, False;
    invalid_wide := λ _ _ _, False;
    write := λ _ src _ w out after, after = w ∧
      out = match src,fail_write with
      | Some Transient,true => Raised Allocation
      | _,_ => Returned tt end;
    abort := λ _ e w after, after = enter w (Abort e);
    release := λ x err w after,
      after = match x with Transient => enter w (Drop err) | _ => w end
  |}.

  Definition fields : list (piece obj text P) :=
    [Field ordinary (Show Repr Receiver); Copy [58]; Field ordinary (Show Str Receiver)].
  Definition attempt := format model fields.

  Lemma first_call :
    effect_at (display model Repr false Receiver) [] (Raised Lookup) [EnterRepr].
  Proof.
    apply (chain_success_at (check_signals methods) (λ _, repr_body methods (Some Receiver))
      tt _ []); first by intros.
    apply (chain_error_at (invoke ReprSlot Receiver) (validate methods ReprSlot)). by intros.
  Qed.

  Lemma first : effect_at attempt [] (Raised Lookup) after_first.
  Proof.
    apply (aborted_at (writer model) _ _ _ _ [EnterRepr]); last by intros.
    apply failed_at. apply first_call.
  Qed.

  Local Lemma checked slot x w y mid s :
    (match slot with BytesMethod => False | _ => True end) ->
    effect_at (invoke slot x) w (Returned y) mid ->
    string_view text_ops mid y s ->
    effect_at (checked_call methods slot x) w (Returned y) mid.
  Proof.
    intros Hslot Hcall Hview.
    apply (chain_success_at (invoke slot x) (validate methods slot) y _ mid); first done.
    have Hgood : expected methods slot mid y by destruct slot; try done; exists s.
    intros out after. split.
    - intros H. inversion H; subst; [done|contradiction].
    - intros [-> ->]. by apply Valid.
  Qed.

  Lemma repr_call_again :
    effect_at (display model Repr false Receiver) retry (Returned Transient) after_repr.
  Proof.
    apply (chain_success_at (check_signals methods) (λ _, repr_body methods (Some Receiver))
      tt _ retry); first by intros.
    apply (checked ReprSlot Receiver _ _ _ [82]); [done|by intros|].
    split; first done. constructor; [unfold codepoint; lia|constructor].
  Qed.

  Lemma str_call :
    effect_at (display model Str false Receiver) after_drop (Returned Tail) success.
  Proof.
    apply (chain_success_at (check_signals methods) (λ _, str_body methods (Some Receiver))
      tt _ after_drop); first by intros.
    apply (checked StrSlot Receiver _ _ _ [83]); [done|by intros|].
    split; first done. constructor; [unfold codepoint; lia|constructor].
  Qed.

  Lemma second :
    effect_at attempt retry (if fail_write then Raised Allocation else Returned Joined)
      (if fail_write then failed_copy else success).
  Proof.
    destruct fail_write eqn:Hfail.
    - apply (aborted_at (writer model) _ _ _ _ (enter after_repr (Drop (Some Allocation))));
        last by intros.
      apply (temporary_at model _ _ _ _ Transient after_repr [82] _ after_repr).
      + apply repr_call_again.
      + split; first done. constructor; [unfold codepoint; lia|constructor].
      + apply (put_at _ _ _ _ _ (Raised Allocation)). intros r after. cbn [writer model append write]. rewrite ?Hfail. tauto.
      + by intros.
    - apply (written_at (writer model) _ _ [82] _ _ after_drop).
      + apply (temporary_at model _ _ _ _ Transient after_repr [82] _ after_repr).
        * apply repr_call_again.
        * split; first done. constructor; [unfold codepoint; lia|constructor].
        * apply (put_at _ _ _ _ _ (Returned tt)). intros r after. cbn [writer model append write]. rewrite ?Hfail. tauto.
        * by intros.
      + apply (written_at (writer model) _ _ [58] _ _ after_drop).
        * apply (put_at _ _ _ _ _ (Returned tt)). intros r after. cbn [writer model append write]. rewrite ?Hfail. tauto.
        * apply (written_at (writer model) _ _ [83] _ _ success).
          -- apply (temporary_at model _ _ _ _ Tail success [83] _ success).
             ++ apply str_call.
             ++ split; first done. constructor; [unfold codepoint; lia|constructor].
             ++ apply (put_at _ _ _ _ _ (Returned tt)). intros r after. cbn [writer model append write]. rewrite ?Hfail. tauto.
             ++ by intros.
          -- intros r after. split.
             ++ intros [[-> ->] _]. done.
             ++ intros [-> ->]. split; first done. split; first done.
                repeat (constructor; [unfold codepoint; lia|]). constructor.
  Qed.

  Theorem retried :
    effect_at (retry_once attempt dismiss) []
      (if fail_write then Raised Allocation else Returned Joined)
      (if fail_write then failed_copy else success).
  Proof.
    apply (retried_at _ _ _ Lookup after_first retry); [apply first|by intros|apply second].
  Qed.
End Trace.
