From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Text.
Import ListNotations.
Local Open Scope Z_scope.

Inductive representation := UCS4 | Wide.
Inductive problem := BadArgument | ExpectedText | InvalidRange | ShortBuffer | EmbeddedNUL.
Definition terminated (s : text) := s ++ [0].
Definition required (copy_null : bool) s := if copy_null then terminated s else s.
Definition writes (cap : Z) s := firstn (Z.to_nat cap) (terminated s).
Definition copied cap s := Z.min cap (character_count s).
Definition short_write (copy_null : bool) cap :=
  if copy_null && (0 <? cap) then [0] else [].
Definition present {A} (old : option A) := match old with None => false | _ => true end.

(* One wchar_t per code point on the Linux target, including surrogates. *)
Definition is_codepoint n := (0 <=? n) && (n <=? 1114111).

Lemma all_codepoints s : forallb is_codepoint s = true <-> valid_text s.
Proof.
  unfold valid_text. rewrite forallb_forall, Forall_forall.
  unfold is_codepoint, codepoint. setoid_rewrite andb_true_iff.
  setoid_rewrite Z.leb_le. reflexivity.
Qed.

Lemma writes_length cap s :
  0 <= cap -> character_count (writes cap s) = Z.min cap (character_count s + 1).
Proof.
  intros Hcap. unfold character_count, writes, terminated.
  rewrite length_firstn, length_app. simpl. lia.
Qed.

Lemma writes_exact s : writes (character_count s) s = s.
Proof.
  unfold writes, character_count, terminated.
  rewrite Nat2Z.id, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

Lemma writes_full cap s :
  character_count s < cap -> writes cap s = terminated s /\ copied cap s = character_count s.
Proof.
  unfold writes, terminated, copied, character_count. intros Hcap.
  rewrite firstn_all2 by (rewrite length_app; simpl; lia). split; [reflexivity|lia].
Qed.

Record wide_model (W O E : Type) := {
  strings : text_model W O E;
  fail : problem -> W -> E -> W -> Prop;
  allocate : representation -> text -> W -> api_result unit E -> W -> Prop;
  discard : text -> W -> W -> Prop
}.
Arguments strings {W O E} _.
Arguments fail {W O E} _.
Arguments allocate {W O E} _.
Arguments discard {W O E} _.

Section WideText.
  Context {W O E : Type}.
  Variable model : wide_model W O E.
  Let tm := strings model.

  Definition failed {A} why w (out : api_result A E) after :=
    exists e, out = Raised e /\ fail model why w e after.

  (* A NULL source is accepted for length zero. When size is -1 the
     caller supplies data up to the first terminator. *)
  Definition from_text (s : text) w out after :=
    if forallb is_codepoint s then build tm s w out after
    else failed InvalidRange w out after.

  Definition from_wide (input : option text) n w out after :=
    match input with
    | None => if n =? 0 then from_text [] w out after else failed BadArgument w out after
    | Some s => from_text s w out after
    end.

  Definition input_ok (input : option text) n :=
    match input with
    | None => True
    | Some s => n = character_count s \/ (n = -1 /\ ~ In 0 s)
    end.

  Definition wide_allowed (has_output : bool) cap := has_output = true -> 0 <= cap.

  Definition as_wide (obj : option O) (has_output : bool) cap w
      (out : api_result Z E) written after :=
    match obj with
    | None => failed BadArgument w out after /\ written = []
    | Some x =>
        match payload tm w x with
        | None => failed ExpectedText w out after /\ written = []
        | Some s => after = w /\
            if has_output then out = Returned (copied cap s) /\ written = writes cap s
            else out = Returned (character_count s + 1) /\ written = []
        end
    end.

  Definition as_ucs4 s (has_output : bool) cap copy_null w
      (out : api_result unit E) written after :=
    if negb has_output || (cap <? 0) then failed BadArgument w out after /\ written = []
    else let chars := required copy_null s in
      if cap <? character_count chars then
        failed ShortBuffer w out after /\ written = short_write copy_null cap
      else out = Returned tt /\ written = chars /\ after = w.

  Lemma query_then_copy x s w cap n written after :
    payload tm w x = Some s ->
    as_wide (Some x) false 0 w (Returned cap) [] w ->
    as_wide (Some x) true cap w (Returned n) written after ->
    after = w /\ n = character_count s /\ written = terminated s.
  Proof.
    intros Hs. unfold as_wide. rewrite Hs. intros [_ [H _]] [-> [Heq ->]].
    injection H as ->. injection Heq as ->. destruct (writes_full (character_count s + 1) s ltac:(lia)).
    auto.
  Qed.

  Lemma copy_fits s cap flag w out written after :
    0 <= cap -> as_ucs4 s true cap flag w out written after -> character_count written <= cap.
  Proof.
    intros Hcap. unfold as_ucs4. apply Z.ltb_ge in Hcap. rewrite Hcap. simpl.
    destruct (Z.ltb_spec cap (character_count (required flag s))).
    - intros [_ ->]. unfold short_write, character_count. apply Z.ltb_ge in Hcap.
      destruct flag; simpl; [destruct (Z.ltb_spec 0 cap)|]; simpl; lia.
    - intros [_ [-> _]]. lia.
  Qed.

  (* The wide-string form allocates before checking for an embedded
     zero. When no length slot was supplied, that error frees the copy. *)
  Definition copy repr (obj : option O) (counted : bool) w (out : api_result text E) after :=
    match obj with
    | None => failed BadArgument w out after
    | Some x =>
        match payload tm w x with
        | None => failed ExpectedText w out after
        | Some s =>
            exists built mid, allocate model repr (terminated s) w built mid /\
            match built with
            | Raised e => out = Raised e /\ after = mid
            | Returned _ =>
                let reject_nul := match repr with UCS4 => false | Wide => negb counted end in
                if reject_nul && existsb (Z.eqb 0) s then
                  exists dropped, discard model (terminated s) mid dropped /\
                                  failed EmbeddedNUL dropped out after
                else out = Returned s /\ valid_text s /\ after = mid
            end
        end
    end.

  Lemma copy_contents repr obj counted w data after :
    copy repr obj counted w (Returned data) after ->
    exists x, obj = Some x /\ string_view tm w x data.
  Proof.
    unfold copy. destruct obj as [x|]; [|intros [err [H _]]; discriminate].
    destruct (payload tm w x) as [s|] eqn:Hx; [|intros [err [H _]]; discriminate].
    intros [[[]|err] [mid [_ H]]]; [|destruct H as [Heq _]; discriminate].
    destruct (_ && _); [destruct H as [d [_ [e [Heq _]]]]; discriminate|].
    destruct H as [Heq [Hvalid _]]. injection Heq as ->. exists x. unfold string_view. auto.
  Qed.

  Lemma uncounted_copy x s w out after :
    payload tm w x = Some s -> In 0 s ->
    copy Wide (Some x) false w out after ->
    exists e, out = Raised e /\
      (allocate model Wide (terminated s) w (Raised e) after \/
       exists mid dropped, allocate model Wide (terminated s) w (Returned tt) mid /\
         discard model (terminated s) mid dropped /\ fail model EmbeddedNUL dropped e after).
  Proof.
    intros Hx Hnul. unfold copy. rewrite Hx.
    assert (H : existsb (Z.eqb 0) s = true) by (apply existsb_exists; exists 0; auto).
    rewrite H. intros [[[]|err] [mid [Halloc Hout]]].
    - destruct Hout as [dropped [Hd [e [-> He]]]]. eauto 8.
    - destruct Hout as [-> ->]. eauto.
  Qed.
End WideText.
