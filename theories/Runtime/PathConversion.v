From Stdlib Require Import ZArith Bool List.
From SnakeEyes.Runtime Require Import Result Text Codecs.
Require SnakeEyes.Runtime.StatefulDecode.
Import ListNotations.
Local Open Scope Z_scope.

Inductive path_kind := TextPath | BytesPath.
Inductive problem := MissingMethod | InvalidResult | EmbeddedNUL (kind : path_kind).

Definition raw_surrogate c := (56448 <=? c) && (c <=? 56575).
Definition fs_char c := if raw_surrogate c then [c - 56320] else utf8_char c.
Definition escaped_path (s bytes : text) :=
  forallb (fun c => negb (surrogate c) || raw_surrogate c) s = true /\
  bytes = flat_map fs_char s.

Definition decoded_path s bytes :=
  escaped_path s bytes /\
  forall decoded, StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false bytes =
                  Some (decoded, []) -> decoded = s.

Example escaped_byte : escaped_path [97;56575;128013] [97;255;240;159;144;141].
Proof. split; reflexivity. Qed.

Record path_model (W O E : Type) := {
  codecs : codec_model W O E;
  (* A lookup may run a descriptor. None covers both absence and an
     explicitly disabled __fspath__. A method invocation is a separate
     callback, followed by release of the bound callable. *)
  special : O -> W -> api_result (option O) E -> W -> Prop;
  invoke : O -> W -> api_result O E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop;
  fail : problem -> option E -> W -> E -> W -> Prop;
  (* True certifies the built-in UTF-8 and surrogateescape semantics for
     the whole conversion. Other filesystem configurations stay abstract. *)
  utf8_escape : W -> bool
}.
Arguments codecs {W O E} _.
Arguments special {W O E} _.
Arguments invoke {W O E} _.
Arguments release {W O E} _.
Arguments fail {W O E} _.
Arguments utf8_escape {W O E} _.

Definition pending {O E} (out : api_result O E) :=
  match out with Raised e => Some e | Returned _ => None end.

Section Paths.
  Context {W O E : Type}.
  Variable model : path_model W O E.
  Let cm := codecs model.
  Local Notation result := (api_result O E).

  Definition view w x : option (path_kind * text) :=
    match payload (strings cm) w x with
    | Some s => Some (TextPath,s)
    | None => option_map (fun bytes => (BytesPath,bytes)) (buffer cm Bytes w x)
    end.

  Definition reject why old w (out : result) after :=
    exists e, out = Raised e /\ fail model why old w e after.

  Definition reject_and_release why x w (out : result) after :=
    exists e mid, out = Raised e /\ fail model why None w e mid /\
                  release model x (Some e) mid after.

  Definition validate x w out after :=
    match view w x with
    | None => reject_and_release InvalidResult x w out after
    | Some _ => out = Returned x /\ after = w
    end.

  Definition call_method f w out after :=
    exists called mid ready, invoke model f w called mid /\
      release model f (pending called) mid ready /\
      match called with
      | Raised e => out = Raised e /\ after = ready
      | Returned x => validate x ready out after
      end.

  (* CPython 3.13 replaces an error during the special lookup with
     a path TypeError. Errors from the actual call propagate. *)
  Definition resolve x w out after :=
    match view w x with
    | Some _ => out = Returned x /\ after = w
    | None => exists found ready, special model x w found ready /\
        match found with
        | Returned (Some f) => call_method f ready out after
        | Returned None => reject MissingMethod None ready out after
        | Raised e => reject MissingMethod (Some e) ready out after
        end
    end.

  Lemma resolved x w path after :
    resolve x w (Returned path) after -> exists kind data, view after path = Some (kind,data).
  Proof.
    unfold resolve. destruct (view w x) as [[kind data]|] eqn:Hview.
    - intros [H ->]. injection H as ->. eauto.
    - intros [[[f|]|err] [ready [_ H]]]; try (destruct H as [e [He _]]; discriminate).
      destruct H as [[obj|e] [mid [checked [_ [_ H]]]]]; [|destruct H as [He _]; discriminate].
      unfold validate in H. destruct (view checked obj) as [[kind data]|] eqn:Hv.
      + destruct H as [Heq ->]. injection Heq as ->. eauto.
      + destruct H as [e [dropped [He _]]]. discriminate.
  Qed.

  Definition accepted kind w x :=
    exists data, view w x = Some (kind,data) /\ ~ In 0 data.

  Definition check kind x w out after :=
    exists data, view w x = Some (kind,data) /\
      if existsb (Z.eqb 0) data then reject_and_release (EmbeddedNUL kind) x w out after
      else out = Returned x /\ after = w.

  Definition transcode kind path input w out after :=
    match kind with
    | BytesPath => encode cm Filesystem None path input w out after
    | TextPath => decode_call cm Filesystem None input w out after
    end.

  Definition compatible kind w input output :=
    utf8_escape model w = true ->
      match kind with
      | BytesPath => escaped_path input output
      | TextPath => decoded_path output input
      end.

  Definition convert_path kind path input w out after :=
    exists encoded mid ready, transcode kind path input w encoded mid /\
      release model path (pending encoded) mid ready /\
      match encoded with
      | Raised e => out = Raised e /\ after = ready
      | Returned output => exists data, view mid output = Some (kind,data) /\
          view ready output = Some (kind,data) /\ compatible kind w input data /\
          check kind output ready out after
      end.

  Definition make_path kind path w out after :=
    match view w path with
    | None => False
    | Some (source,data) =>
        match source, kind with
        | TextPath, TextPath | BytesPath, BytesPath => check kind path w out after
        | _, _ => convert_path kind path data w out after
        end
    end.

  Definition convert kind x w out after :=
    exists resolved mid, resolve x w resolved mid /\
      match resolved with
      | Raised e => out = Raised e /\ after = mid
      | Returned path => make_path kind path mid out after
      end.

  Lemma accepted_result kind x w y after :
    check kind x w (Returned y) after -> accepted kind after y.
  Proof.
    intros [data [Hview H]]. destruct (existsb (Z.eqb 0) data) eqn:Hnul.
    - destruct H as [e [mid [He _]]]. discriminate.
    - destruct H as [Heq ->]. injection Heq as ->. exists data. split; [assumption|].
      intros Hin. assert (existsb (Z.eqb 0) data = true) by (apply existsb_exists; exists 0; auto).
      congruence.
  Qed.

  Lemma converted kind x w y after :
    convert kind x w (Returned y) after -> accepted kind after y.
  Proof.
    intros [[path|err] [mid [_ H]]]; [|destruct H as [He _]; discriminate].
    unfold make_path in H. destruct (view mid path) as [[source data]|]; [|contradiction].
    destruct kind, source; try (eapply accepted_result; eassumption).
    all: destruct H as [[z|e] [built [ready [_ [_ H]]]]];
      [destruct H as [output [_ [_ [_ H]]]]; eapply accepted_result; eassumption
      |destruct H as [Heq _]; discriminate].
  Qed.

  Lemma pass_through kind x data w out after :
    view w x = Some (kind,data) -> ~ In 0 data -> convert kind x w out after ->
    out = Returned x /\ after = w.
  Proof.
    intros Hview Hnul [obj [mid [Hresolve H]]]. unfold resolve in Hresolve.
    rewrite Hview in Hresolve. destruct Hresolve as [-> ->]. unfold make_path in H.
    rewrite Hview in H. destruct kind; unfold check in H;
      destruct H as [s [Hs H]]; rewrite Hview in Hs; injection Hs as <-;
      destruct (existsb (Z.eqb 0) data) eqn:He; try assumption;
      apply existsb_exists in He; destruct He as [c [Hin Hc]];
      apply Z.eqb_eq in Hc; subst; contradiction.
  Qed.

  Lemma embedded_nul kind x data w out after :
    view w x = Some (kind,data) -> In 0 data ->
    convert kind x w out after ->
    reject_and_release (EmbeddedNUL kind) x w out after.
  Proof.
    intros Hview Hin [obj [mid [Hresolve H]]].
    assert (existsb (Z.eqb 0) data = true) as Hnul.
    { apply existsb_exists. exists 0. auto. }
    unfold resolve in Hresolve. rewrite Hview in Hresolve.
    destruct Hresolve as [-> ->]. unfold make_path in H. rewrite Hview in H.
    destruct kind; destruct H as [s [Hs H]]; rewrite Hview in Hs;
      injection Hs as <-; rewrite Hnul in H; assumption.
  Qed.
End Paths.
