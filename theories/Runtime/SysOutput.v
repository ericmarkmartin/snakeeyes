From Stdlib Require Import String List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata SysObjects
  Codecs SourceLine StringFormat.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive stream := Stdout | Stderr.
Inductive style := Write | Format.

Definition stream_name channel :=
  match channel with Stdout => ascii "stdout" | Stderr => ascii "stderr" end.
Definition marker := ascii "... truncated".
Definition capacity := 1000%nat.

Record output_model (W O E : Type) := {
  sys : system W O E;
  codecs : codec_model W O E;
  key : stream -> O;
  lost : stream -> W -> E -> W -> Prop;
  (* Includes method lookup, call, reentry and temporary argument
     setup. A successful write may return an arbitrary Python object. *)
  write : O -> O -> effect W O E;
  (* PyUnicode_AsUTF8 on the message may allocate a cache. *)
  cache : O -> effect W unit E;
  (* The C library can change errno and the state of the real streams.
     The bound and the output on success are imposed below. *)
  printf : template -> text -> W -> Z -> text -> W -> Prop;
  fputs : stream -> text -> option E -> W -> W -> Prop;
  (* Install the saved exception before dropping a temporary error. *)
  discard : option E -> E -> W -> W -> Prop
}.
Arguments sys {W O E} _.
Arguments codecs {W O E} _.
Arguments key {W O E} _.
Arguments lost {W O E} _.
Arguments write {W O E} _.
Arguments cache {W O E} _.
Arguments printf {W O E} _.
Arguments fputs {W O E} _.
Arguments discard {W O E} _.

Section Output.
  Context {W O E : Type}.
  Variable m : output_model W O E.
  Let release := SysObjects.release (sys m).
  Let clear := SysObjects.clear (sys m).
  Let tm := Codecs.strings (codecs m).

  (* _PySys_GetRequiredAttr takes a strong reference once. Both the
     message and the marker use this file, even across redirection. *)
  Definition target channel : effect W O E := fun w =>
    match sysdict (sys m) w with
    | None => reject (missing_sys (sys m)) w
    | Some _ => fun result after =>
        string_view tm w (key m channel) (stream_name channel) /\
        chain (SysObjects.lookup (sys m) (key m channel)) (fun found =>
        match found with
        | Some file => succeed file
        | None => reject (lost m channel)
        end) w result after
    end.

  Definition with_target channel (use : option O -> effect W unit E) : effect W unit E :=
    fun w result after => exists file mid,
      quiet clear (target channel) w file mid /\
      match file with
      | Some f => cleanup release f (use file) mid result after
      | None => use file mid result after
      end.

  Definition raw channel data : effect W unit E :=
    fun w result after => result = Returned tt /\ fputs m channel data None w after.

  (* The first failed attempt is cleared before the C fallback. *)
  Definition fallback file (attempt : O -> effect W unit E) (retry : effect W unit E)
      : effect W unit E :=
    match file with
    | None => retry
    | Some f => fun w result after =>
        (result = Returned tt /\ attempt f w (Returned tt) after) \/
        exists mid, quiet clear (attempt f) w None mid /\ retry mid result after
    end.

  Definition send file message :=
    chain (write m file message) (fun result => cleanup release result (succeed tt)).

  Definition strict data file :=
    chain (decode_call (codecs m) UTF8 None data) (fun message =>
      cleanup release message (send file message)).

  (* The marker has a separate write attempt. Its error, if any, is
     still pending during fputs and the final file release. *)
  Definition append_marker channel (file : option O) : effect W unit E :=
    match file with
    | None => raw channel marker
    | Some f => fun w result after =>
        match result with
        | Returned _ => strict marker f w result after
        | Raised e => exists mid, strict marker f w result mid /\
          fputs m channel marker (Some e) mid after
        end
    end.

  Definition write_result channel code contents file :=
    chain (fallback file (strict contents) (raw channel contents)) (fun _ =>
      if shortened capacity code then append_marker channel file else succeed tt).

  Definition write_bytes channel pat arg : effect W unit E :=
    fun w result after => exists code contents mid,
      printf m pat arg w code contents mid /\
      bounded capacity (bytes pat arg) code contents /\
      with_target channel (write_result channel code contents) mid result after.

  (* The Unicode path constructs the whole message first. A formatting
     exception skips even the stream lookup. Its fallback writes the
     UTF-8 of that message, including any replacement characters. *)
  Definition format_text channel pat arg : effect W unit E :=
    let s := unicode pat arg in
    chain (Text.build tm s) (fun message =>
      cleanup release message (with_target channel (fun file =>
        fallback file (fun f => send f message)
          (chain (cache m message) (fun _ => raw channel (flat_map utf8_char s)))))).

  Definition output which channel pat arg saved w after :=
    let action := match which with Write => write_bytes | Format => format_text end in
    action channel pat arg w (Returned tt) after \/
    exists e mid, action channel pat arg w (Raised e) mid /\ discard m saved e mid after.

  Lemma intact channel pat arg code contents w after file :
    bounded capacity (bytes pat arg) code contents ->
    0 <= code -> (length (bytes pat arg) <= capacity)%nat ->
    (write_result channel code contents file w (Returned tt) after <->
      fallback file (strict (bytes pat arg)) (raw channel (bytes pat arg)) w (Returned tt) after).
  Proof.
    intros [[-> [_ ->]]|[Hneg _]] Hsign Hlen; [|lia].
    assert (Hshort : shortened capacity (Z.of_nat (length (bytes pat arg))) = false).
    { unfold shortened. rewrite orb_false_iff, !Z.ltb_ge. lia. }
    unfold write_result. rewrite Hshort, firstn_all2 by assumption.
    rewrite chain_returned. split.
    - intros [[] [mid [H [_ ->]]]]. exact H.
    - intros H. exists tt, after. split; [assumption|split; reflexivity].
  Qed.

  Lemma redirected_marker channel code contents file w result after :
    shortened capacity code = true ->
    write_result channel code contents (Some file) w result after ->
    exists mid, fallback (Some file) (strict contents) (raw channel contents)
      w (Returned tt) mid /\ append_marker channel (Some file) mid result after.
  Proof.
    intros Hshort [[[]|e] [mid [H Hnext]]].
    - rewrite Hshort in Hnext. eauto.
    - destruct H as [[H _]|[k [_ [H _]]]]; discriminate.
  Qed.

  Lemma format_failed channel pat arg saved w e mid after :
    Text.build tm (unicode pat arg) w (Raised e) mid -> discard m saved e mid after ->
    output Format channel pat arg saved w after.
  Proof.
    intros Hfail Hdrop. right. exists e, mid. split; [|assumption].
    unfold format_text. apply chain_raised. auto.
  Qed.
End Output.
