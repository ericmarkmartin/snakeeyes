From Stdlib Require Import List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Representation Integral.
Import ListNotations.
Local Open Scope Z_scope.

Inductive problem :=
  | NullReader | InvalidLine | EndOfFile | NullWriter | NullTextWriter
  | MissingFileno | InvalidFileno | NegativeDescriptor.
Inductive line_kind := TextLine | BytesLine.

(* The obsolete name argument is ignored. The open callback includes
   argument construction, UTF-8 decoding and all descriptor effects. *)
Record open_request := OpenRequest {
  descriptor : Z;
  mode : option text;
  buffering : Z;
  encoding : option text;
  errors : option text;
  newline : option text;
  closefd : bool
}.

Inductive arguments (O : Type) :=
  | NoArgs | WriteArg (value : O) | OpenArgs (request : open_request).
Arguments NoArgs {O}.
Arguments WriteArg {O} _.
Arguments OpenArgs {O} _.

Record file_model (W O E : Type) := {
  representations : render_model W O E;
  integers : integral_model W O E;
  is_bool : W -> O -> bool;
  warn_bool : O -> effect W unit E;
  get_fileno : O -> effect W (option O) E;
  get_writer : O -> effect W O E;
  import_open : effect W O E;
  invoke : O -> arguments O -> effect W O E;
  readline : O -> option Z -> effect W O E;
  (* Consumes the raw line, even on failure. Bytes may resize in place. *)
  shorten : line_kind -> O -> text -> effect W O E;
  release : O -> option E -> W -> W -> Prop;
  fail : problem -> W -> E -> W -> Prop
}.
Arguments representations {W O E} _.
Arguments integers {W O E} _.
Arguments is_bool {W O E} _.
Arguments warn_bool {W O E} _.
Arguments get_fileno {W O E} _.
Arguments get_writer {W O E} _.
Arguments import_open {W O E} _.
Arguments invoke {W O E} _.
Arguments readline {W O E} _.
Arguments shorten {W O E} _.
Arguments release {W O E} _.
Arguments fail {W O E} _.

Definition limit n := if 0 <? n then Some n else None.
Definition style flags := if Z.testbit flags 0 then Str else Repr.

Section Files.
  Context {W O E : Type}.
  Variable model : file_model W O E.
  Let cm := codecs (representations model).
  Let tm := strings cm.
  Let drop := @cleanup W O O E (release model).

  Definition from_fd request :=
    chain (import_open model) (fun f => drop f (invoke model f (OpenArgs request))).

  Definition line_view w x : option (line_kind * text) :=
    match buffer cm Bytes w x with
    | Some s => Some (BytesLine, s)
    | None => option_map (fun s => (TextLine, s)) (payload tm w x)
    end.

  Definition reject_line why x : effect W O E :=
    fun w out after => exists mid, release model x None w mid /\
                                 reject (fail model why) mid out after.

  Definition strip kind x data : effect W O E :=
    fun w out after => shorten model kind x data w out after /\
      match out with
      | Returned y => line_view after y = Some (kind,data)
      | Raised _ => True
      end.

  Definition finish_line n x : effect W O E :=
    fun w =>
      match line_view w x with
      | None => reject_line InvalidLine x w
      | Some (kind,data) =>
          if n <? 0 then
            match data with
            | [] => reject_line EndOfFile x w
            | _ => if last data 0 =? 10 then strip kind x (removelast data) w
                   else succeed x w
            end
          else succeed x w
      end.

  Definition get_line file n : effect W O E :=
    match file with
    | None => reject (fail model NullReader)
    | Some f => chain (readline model f (limit n)) (finish_line n)
    end.

  Lemma line_result file n w y after :
    get_line file n w (Returned y) after ->
    exists kind data, line_view after y = Some (kind,data).
  Proof.
    destruct file as [f|]; [|intros [e [H _]]; discriminate].
    unfold get_line. rewrite chain_returned. intros [x [mid [_ H]]].
    unfold finish_line in H. destruct (line_view mid x) as [[kind data]|] eqn:view.
    - destruct (n <? 0); [|destruct H as [He ->]; injection He as ->; eauto].
      destruct data as [|c rest]; [destruct H as [ready [_ [e [He _]]]]; discriminate|].
      destruct (last _ _ =? _).
      + destruct H as [_ H]. eauto.
      + destruct H as [He ->]. injection He as ->. eauto.
    - destruct H as [ready [_ [e [He _]]]]. discriminate.
  Qed.

  Lemma untrimmed_line f n w y after :
    0 <= n -> get_line (Some f) n w (Returned y) after ->
    readline model f (limit n) w (Returned y) after.
  Proof.
    intros Hn. unfold get_line. rewrite chain_returned. intros [x [mid [Hread H]]].
    unfold finish_line in H. destruct (line_view mid x) as [[kind data]|].
    - apply Z.ltb_ge in Hn. rewrite Hn in H. destruct H as [He ->]. injection He as ->. assumption.
    - destruct H as [ready [_ [e [He _]]]]. discriminate.
  Qed.

  (* Writer lookup precedes rendering. On a successful call the reference
     to its ignored result is released after the value and the writer. *)
  Definition write_via writer item flags :=
    chain
      (drop writer
        (chain (render (representations model) (style flags) item)
          (fun value => drop value (invoke model writer (WriteArg value)))))
      (fun answer => cleanup (release model) answer (succeed tt)).

  Definition write_object item file flags : effect W unit E :=
    match file with
    | None => reject (fail model NullWriter)
    | Some f => chain (get_writer model f) (fun writer => write_via writer item flags)
    end.

  Definition materialize data : effect W O E :=
    fun w out after => decode_call cm UTF8 None data w out after /\
      match out with Returned x => exact_string tm after x = true | Raised _ => True end.

  Definition write_text data file old : effect W unit E :=
    match old with
    | Some e => fun w out after => out = Raised e /\ after = w
    | None =>
        match file with
        | None => reject (fail model NullTextWriter)
        | Some f => chain (materialize data)
            (fun x => cleanup (release model) x (write_object (Some x) (Some f) 1))
        end
    end.

  Definition echo file :=
    chain (get_line (Some file) 0)
      (fun x => cleanup (release model) x (write_object (Some x) (Some file) 1)).

  Lemma echo_success file w after :
    echo file w (Returned tt) after ->
    exists x read written kind data,
      readline model file None w (Returned x) read /\
      line_view read x = Some (kind,data) /\
      write_object (Some x) (Some file) 1 read (Returned tt) written /\
      release model x None written after.
  Proof.
    unfold echo. rewrite chain_returned. intros [x [read [Hread [written [Hwrite Hrelease]]]]].
    destruct (line_result _ _ _ _ _ Hread) as [kind [data Hview]].
    exists x, read, written, kind, data. split; [|auto]. apply (untrimmed_line _ 0); auto; lia.
  Qed.

  Variable maximum : Z.

  Definition as_int n : effect W Z E :=
    if (-(maximum + 1) <=? n) && (n <=? maximum) then succeed n
    else reject (raise_integer (integers model) OutsideRange).

  Definition from_fileno x : effect W Z E :=
    fun w => match integer_payload (integers model) w x with
    | Some n => as_int n w
    | None => reject (fail model InvalidFileno) w
    end.

  Definition try_method method : effect W Z E :=
    match method with
    | None => reject (fail model MissingFileno)
    | Some f => chain (drop f (invoke model f NoArgs))
        (fun x => cleanup (release model) x (from_fileno x))
    end.

  (* Only passing a boolean directly warns. A fileno method returning a
     boolean follows the ordinary integer path. Neither tries __index__. *)
  Definition extract_fd x : effect W Z E :=
    fun w => match integer_payload (integers model) w x with
    | Some n =>
        if is_bool model w x then chain (warn_bool model x) (fun _ => as_int n) w
        else as_int n w
    | None => chain (get_fileno model x) try_method w
    end.

  Definition check_fd n : effect W Z E :=
    if n <? 0 then reject (fail model NegativeDescriptor) else succeed n.

  Definition file_descriptor x := chain (extract_fd x) check_fd.

  Lemma direct_fd x n w out after :
    integer_payload (integers model) w x = Some n ->
    is_bool model w x = false -> 0 <= n <= maximum ->
    file_descriptor x w out after -> out = Returned n /\ after = w.
  Proof.
    intros Hx Hb Hn [[m|e] [mid [Hfirst Hnext]]].
    all: unfold extract_fd in Hfirst; rewrite Hx, Hb in Hfirst; unfold as_int in Hfirst;
      rewrite (proj2 (Z.leb_le (-(maximum+1)) n) ltac:(lia)), (proj2 (Z.leb_le n maximum) ltac:(lia)) in Hfirst.
    - destruct Hfirst as [He ->]. injection He as ->. unfold check_fd in Hnext.
      rewrite (proj2 (Z.ltb_ge n 0) ltac:(lia)) in Hnext. assumption.
    - destruct Hfirst as [He _]. discriminate.
  Qed.

  Lemma as_int_bound n w value after :
    as_int n w (Returned value) after -> value <= maximum.
  Proof.
    unfold as_int. destruct (_ && _) eqn:H.
    - intros [He _]. injection He as ->. apply andb_true_iff in H as [_ H].
      apply Z.leb_le in H. assumption.
    - intros [err [He _]]. discriminate.
  Qed.

  Lemma extract_bound x w value after :
    extract_fd x w (Returned value) after -> value <= maximum.
  Proof.
    unfold extract_fd. destruct (integer_payload _ _ _) as [n|].
    - destruct (is_bool _ _ _).
      + rewrite chain_returned. intros [[] [ready [_ H]]]. eapply as_int_bound. exact H.
      + apply as_int_bound.
    - rewrite chain_returned. intros [[method|] [ready [_ H]]].
      + unfold try_method in H. rewrite chain_returned in H.
        destruct H as [result [checked [_ [mid [H _]]]]].
        unfold from_fileno in H. destruct (integer_payload _ _ _) in H.
        * eapply as_int_bound. exact H.
        * destruct H as [err [He _]]. discriminate.
      + destruct H as [err [He _]]. discriminate.
  Qed.

  Lemma descriptor_bound x w value after :
    file_descriptor x w (Returned value) after -> 0 <= value <= maximum.
  Proof.
    unfold file_descriptor. rewrite chain_returned. intros [n [ready [Hfd Hcheck]]].
    unfold check_fd in Hcheck. destruct (n <? 0) eqn:Hnegative.
    - destruct Hcheck as [e [He _]]. discriminate.
    - destruct Hcheck as [He _]. injection He as ->.
      split; [apply Z.ltb_ge; assumption|eapply extract_bound; eassumption].
  Qed.
End Files.
