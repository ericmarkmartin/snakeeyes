From Stdlib Require Import List Bool ZArith.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Errors WarningPolicy.
Import ListNotations.
Local Open Scope Z_scope.

Record source_frame (O : Type) := Frame {
  frame_file : O;
  frame_line : Z;
  globals : O;
  internal : bool
}.
Arguments Frame {O} _ _ _ _.
Arguments frame_file {O} _.
Arguments frame_line {O} _.
Arguments globals {O} _.
Arguments internal {O} _.

(* When the top frame is external CPython skips internal importlib
   frames in the rest of the stack. An internal top counts all frames. *)
Definition select_frame {O} (frames : list (source_frame O)) level :=
  let candidates :=
    match frames with
    | [] => []
    | top :: rest =>
        if internal top then frames
        else top :: filter (fun f => negb (internal f)) rest
    end in
  nth_error candidates (Z.to_nat (level - 1)).

Definition system_file : text := [60;115;121;115;62].
Definition unknown_module : text := [60;117;110;107;110;111;119;110;62].

Definition derive (name : text) :=
  match rev name with
  | [] => unknown_module
  | 121 :: 112 :: 46 :: rest => rev rest
  | _ => name
  end.

Example strip_py : derive [112;47;109;46;112;121] = [112;47;109].
Proof. reflexivity. Qed.

Record warning_model (W O E : Type) := {
  policy : warning_policy W O E;
  warning_class : O;
  runtime_warning : O;
  same : forall x y : O, {x = y} + {x <> y};
  frames : W -> list (source_frame O);
  (* Select the frame globals or sys dictionary and obtain or create
     its warning registry. Module None represents interpreter shutdown. *)
  setup : option (source_frame O) -> effect W (origin O) E;
  dictionary : W -> O -> bool;
  invalid_registry : W -> E -> W -> Prop;
  module_for : O -> effect W O E;
  make_warning : O -> O -> effect W O E;
  make_key : notice O -> effect W unit E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments policy {W O E} _.
Arguments warning_class {W O E} _.
Arguments runtime_warning {W O E} _.
Arguments same {W O E} _.
Arguments frames {W O E} _.
Arguments setup {W O E} _.
Arguments dictionary {W O E} _.
Arguments invalid_registry {W O E} _.
Arguments module_for {W O E} _.
Arguments make_warning {W O E} _.
Arguments make_key {W O E} _.
Arguments release {W O E} _.

Section Warnings.
  Context {W O E : Type}.
  Variable model : warning_model W O E.
  Let rules := policy model.
  Let em := errors rules.
  Let ev := exceptions em.
  Let cm := message_codec em.
  Let tm := strings cm.
  Let none := none_object ev.
  Let drop := @cleanup W unit O E (release model).
  Local Notation status := (effect W unit E).

  Definition admissible w category :=
    match category with
    | None => True
    | Some cls => class_valid ev w cls /\ subclass ev w cls (warning_class model) = true
    end.

  Definition selected category :=
    match category with None => runtime_warning model | Some cls => cls end.

  Definition decode encoding bytes := decode_call cm encoding None bytes.

  Definition context level : effect W (origin O) E :=
    fun w out after =>
      let chosen := select_frame (frames model w) level in
      setup model chosen w out after /\
      match out with
      | Raised _ => True
      | Returned info => registry info <> None /\
          match chosen with
          | Some f => filename info = frame_file f /\ line info = frame_line f
          | None => string_view tm after (filename info) system_file /\ line info = 0
          end
      end.

  Definition default_module file : effect W O E :=
    fun w out after => module_for model file w out after /\
      match out with
      | Raised _ => True
      | Returned name => exists s,
          string_view tm w file s /\ string_view tm after name (derive s)
      end.

  Definition local_registry reg :=
    match reg with
    | None => None
    | Some obj => if same model obj none then None else Some obj
    end.

  Definition check_registry reg : status :=
    fun w =>
      match local_registry reg with
      | None => succeed tt w
      | Some obj =>
          if dictionary model w obj then succeed tt w else reject (invalid_registry model) w
      end.

  (* The category constructor runs even when the registry will later
     suppress this warning, and even for an "ignore" filter. *)
  Definition dispatch category msg file lineno modname reg :=
    let cls := selected category in
    let info := Origin file lineno modname (local_registry reg) in
    chain (make_warning model cls msg) (fun value =>
      let n := Notice cls msg value info in
      drop value (chain (make_key model n) (fun _ => issue rules n))).

  Definition report category msg file lineno modname reg :=
    match modname with
    | Some name =>
        if same model name none then succeed tt else
        chain (check_registry reg) (fun _ => dispatch category msg file lineno name reg)
    | None =>
        chain (check_registry reg) (fun _ =>
          chain (default_module file)
            (fun name => drop name (dispatch category msg file lineno name reg)))
    end.

  Definition drop_optional obj (body : status) :=
    match obj with Some value => drop value body | None => body end.

  Definition at_frame category msg info :=
    drop (module_name info) (drop_optional (registry info)
      (drop (filename info)
        (report category msg (filename info) (line info) (Some (module_name info)) (registry info)))).

  Definition warn category bytes level :=
    chain (decode UTF8 bytes) (fun msg => drop msg
      (chain (context level) (at_frame category msg))).

  Definition supplied_module raw (next : option O -> status) :=
    match raw with
    | None => next None
    | Some bytes => chain (decode UTF8 bytes) (fun name => drop name (next (Some name)))
    end.

  Definition explicit category bytes path lineno modname reg :=
    chain (decode UTF8 bytes) (fun msg => drop msg
      (chain (decode Filesystem path) (fun file => drop file
        (supplied_module modname (fun name => report category msg file lineno name reg))))).

  Lemma shutdown category msg file lineno reg :
    report category msg file lineno (Some none) reg = succeed tt.
  Proof. unfold report. destruct (same _ _ _); [reflexivity|contradiction]. Qed.

  Lemma first_frame top rest :
    select_frame (top :: rest : list (source_frame O)) 1 = Some top.
  Proof. unfold select_frame. destruct (internal top); reflexivity. Qed.

  Lemma missing_frame level w info after :
    select_frame (frames model w) level = None ->
    context level w (Returned info) after ->
    string_view tm after (filename info) system_file /\ line info = 0.
  Proof. intros Hframe [_ [_ H]]. now rewrite Hframe in H. Qed.

  Lemma dispatched category msg file lineno modname reg w after :
    dispatch category msg file lineno modname reg w (Returned tt) after ->
    exists value built ready done,
      make_warning model (selected category) msg w (Returned value) built /\
      let n := Notice (selected category) msg value
        (Origin file lineno modname (local_registry reg)) in
      make_key model n built (Returned tt) ready /\
      issue rules n ready (Returned tt) done /\
      release model value None done after.
  Proof.
    unfold dispatch. rewrite chain_returned.
    intros [value [built [Hmake [done [Hkey Hrelease]]]]].
    apply chain_returned in Hkey. destruct Hkey as [[] [ready [Hkey Hissue]]].
    exists value, built, ready, done. auto.
  Qed.
End Warnings.
