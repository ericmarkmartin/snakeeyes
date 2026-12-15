From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Errors Raise.
Import ListNotations.
Local Open Scope Z_scope.

(* The first filename is required whenever the second one is present.
   Passing a Python None object is distinct from omitting an argument. *)
Inductive files (O : Type) :=
  | NoFile
  | One (first : O)
  | Both (first second : O).
Arguments NoFile {O}.
Arguments One {O} _.
Arguments Both {O} _ _.

Definition single {O} (arg : option O) :=
  match arg with Some x => One x | None => NoFile end.

Inductive argument (O : Type) := Number (n : Z) | Object (x : O).
Arguments Number {O} _.
Arguments Object {O} _.

(* CPython includes a zero winerror argument in the two-file form
   even on POSIX. A custom constructor can observe it. *)
Definition positional {O} n (msg : O) names :=
  [Number n; Object msg] ++
    match names with
    | NoFile => []
    | One x => [Object x]
    | Both x y => [Object x; Number 0; Object y]
    end.

Definition surrogateescape : text := [115;117;114;114;111;103;97;116;101;101;115;99;97;112;101].
Definition fallback : text := [69;114;114;111;114].

Record errno_model (W O E : Type) := {
  raising_model : raiser W O E;
  eintr : Z;
  check_signals : effect W unit E;
  strerror : W -> Z -> text;
  call_constructor : O -> list (argument O) -> effect W O E;
  os_error : O;
  blocking_io_error : O;
  errno_class : W -> Z -> O;
  error_fields : W -> E -> option (Z * O);
  filenames : W -> E -> option (O * O)
}.
Arguments raising_model {W O E} _.
Arguments eintr {W O E} _.
Arguments check_signals {W O E} _.
Arguments strerror {W O E} _.
Arguments call_constructor {W O E} _.
Arguments os_error {W O E} _.
Arguments blocking_io_error {W O E} _.
Arguments errno_class {W O E} _.
Arguments error_fields {W O E} _.
Arguments filenames {W O E} _.

Section Errno.
  Context {W O E : Type}.
  Variable model : errno_model W O E.
  Let r := raising_model model.
  Let view := exceptions (errors r).
  Let codec := message_codec (errors r).
  Let none := none_object view.

  Definition decode_message n : effect W O E :=
    fun w => if n =? 0 then decode_call codec UTF8 None fallback w
      else decode_call codec Locale (Some surrogateescape) (strerror model w n) w.

  Definition file_fields w e names :=
    match names with
    | NoFile => filenames model w e = Some (none, none)
    | One x => filenames model w e = Some (x, none)
    | Both x y =>
        (x = none -> filenames model w e = Some (none, none)) /\
        (x <> none -> filenames model w e = Some (x, y))
    end.

  (* OSError chooses a built-in subclass according to its errno map.
     BlockingIOError may interpret a numeric third argument as a write
     count, so defer its filename fields in the nonempty case. *)
  Definition construct cls n msg names : effect W O E :=
    fun w out after =>
      call_constructor model cls (positional n msg names) w out after /\
      match out with
      | Raised _ => True
      | Returned x => cls = os_error model ->
          exists e, instance_of view after x = Some e /\
            class_of view after e = errno_class model w n /\
            error_fields model after e = Some (n,msg) /\
            (errno_class model w n <> blocking_io_error model \/ names = NoFile ->
              file_fields after e names)
      end.

  Definition make_error cls n names :=
    chain (decode_message n) (fun msg =>
      cleanup (release r) msg (construct cls n msg names)).

  Definition report cls n names := raise_constructed r (make_error cls n names).

  (* Keep the original errno even if checking for pending signals or
     decoding a filename changes the thread's current errno. *)
  Definition set_errno cls n names : raising W E :=
    if n =? eintr model then then_raise (check_signals model) (fun _ => report cls n names)
    else report cls n names.

  Definition set_filename cls n (file : option text) : raising W E :=
    match file with
    | None => set_errno cls n NoFile
    | Some bytes =>
        then_raise (decode_call codec Filesystem None bytes)
          (fun x => on_raise (release r) x (set_errno cls n (One x)))
    end.

  Lemma interrupted cls names w e after :
    set_errno cls (eintr model) names w e after <->
    check_signals model w (Raised e) after \/
    exists mid, check_signals model w (Returned tt) mid /\
      report cls (eintr model) names mid e after.
  Proof.
    unfold set_errno. rewrite Z.eqb_refl. split.
    - intros [H|[[] [mid [H Hnext]]]]; eauto.
    - intros [H|[mid [H Hnext]]]; [left; assumption|].
      right. exists tt, mid. auto.
  Qed.

  Lemma regular cls n names :
    n <> eintr model -> set_errno cls n names = report cls n names.
  Proof. intros H. unfold set_errno. apply Z.eqb_neq in H. now rewrite H. Qed.

  Lemma filename_number cls n bytes w e after :
    set_filename cls n (Some bytes) w e after ->
    decode_call codec Filesystem None bytes w (Raised e) after \/
    exists x mid ready,
      decode_call codec Filesystem None bytes w (Returned x) mid /\
      set_errno cls n (One x) mid e ready /\ release r x (Some e) ready after.
  Proof.
    intros [H|[x [mid [H [ready [Hset Hdrop]]]]]]; [auto|].
    right. exists x, mid, ready. auto.
  Qed.

  Lemma os_error_result n names w x after :
    make_error (os_error model) n names w (Returned x) after ->
    exists msg decoded e built,
      decode_message n w (Returned msg) decoded /\
      call_constructor model (os_error model) (positional n msg names) decoded (Returned x) built /\
      instance_of view built x = Some e /\ class_of view built e = errno_class model decoded n /\
      error_fields model built e = Some (n,msg) /\
      (errno_class model decoded n <> blocking_io_error model \/ names = NoFile ->
        file_fields built e names) /\
      release r msg None built after.
  Proof.
    unfold make_error. rewrite chain_returned.
    intros [msg [decoded [Hmsg [built [[Hmake Hfields] Hdrop]]]]].
    destruct (Hfields eq_refl) as [e [Hx [Hcls [Hdata Hnames]]]].
    exists msg, decoded, e, built. repeat split; assumption.
  Qed.
End Errno.
