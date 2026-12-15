From Stdlib Require Import List ZArith Bool ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Names Modules FrameScopes
  Evaluation ImportCache ImportExecution.
Require SnakeEyes.Runtime.SourceLine.
Import ListNotations.
Local Open Scope Z_scope.

(* A normalized descriptor carries exactly the readable image bytes.
   The sign bit preserves the legacy negative-size package encoding. *)
Record entry := Entry {
  image : option text;
  package_flag : bool;
  negative_size : bool
}.
Definition package e := package_flag e || negative_size e.

Record catalog := Catalog {
  bootstrap : list (text * entry);
  custom : list (text * entry);
  standard : list (text * entry);
  tests : list (text * entry);
  enabled : bool;
  aliases : list (text * option text)
}.

Fixpoint first {X} key (entries : list (text * X)) :=
  match entries with
  | [] => None
  | (name,data) :: rest =>
      match list_eq_dec Z.eq_dec key name with left _ => Some data | right _ => first key rest end
  end.

Definition search c key :=
  first key (bootstrap c ++ custom c ++ if enabled c then standard c ++ tests c else []).

Definition original c key :=
  match first key (aliases c) with Some alias => alias | None => Some key end.

Inductive problem := Excluded | InvalidImage | NotCode.
Inductive selection :=
  | Absent
  | Blocked (why : problem)
  | Found (data : text) (is_package : bool) (origin : option text).

Definition select c key :=
  match search c key with
  | None => Absent
  | Some e => match image e with
              | None => Blocked Excluded
              | Some [] | Some (0 :: _) => Blocked InvalidImage
              | Some data => Found data (package e) (original c key)
              end
  end.

Example custom_excludes :
  select (Catalog [] [([97],Entry None false false)]
    [([97],Entry (Some [1]) false false)] [] true []) [97] = Blocked Excluded.
Proof. reflexivity. Qed.

Example bootstrap_first :
  select (Catalog [([97],Entry (Some [1]) false true)] [([97],Entry None false false)]
    [] [] false [([97],Some [98])]) [97] = Found [1] true (Some [98]).
Proof. reflexivity. Qed.

Definition path_key : text := [95;95;112;97;116;104;95;95].
Definition original_key : text := [95;95;111;114;105;103;110;97;109;101;95;95].

Record frozen_model (W A O P E : Type) := {
  execution : execution_model W A O P E;
  entries : W -> catalog;
  utf8_name : O -> effect W text E;
  unmarshal : text -> effect W O E;
  empty_list : effect W O E;
  fail : problem -> O -> W -> E -> W -> Prop
}.
Arguments execution {W A O P E} _.
Arguments entries {W A O P E} _.
Arguments utf8_name {W A O P E} _.
Arguments unmarshal {W A O P E} _.
Arguments empty_list {W A O P E} _.
Arguments fail {W A O P E} _.

Section Frozen.
  Context {W A O P E : Type}.
  Variable m : frozen_model W A O P E.
  Let exec := execution m.
  Let reg := registry exec.
  Let ops := module_ops reg.
  Let ns := names ops.
  Let ev := engine exec.
  Local Notation drop := (release_value ops).

  Definition key_bytes name : effect W text E := fun w out after =>
    utf8_name m name w out after /\
    match out with
    | Raised _ => True
    | Returned key => ~ In 0 key /\ exists s,
        string_view (strings (codec_ops ops)) after name s /\ encode_relation (codec_ops ops) w UTF8 None name s key
    end.

  (* Object entry suppresses name conversion errors. The C-string entry
     interns the name before reaching this step and propagates failure. *)
  Definition choose name w selected after :=
    match same reg name (none_value ops) with
    | left _ => selected = Absent /\ after = w
    | right _ => exists key, SourceLine.quiet (clear (frames ev)) (key_bytes name) w key after /\
        selected = match key with None => Absent | Some k => select (entries m after) k end
    end.

  Definition read_code name data : effect W O E :=
    chain (on_failure (unmarshal m data)
      (fun e w err after => exists cleared,
        clear (frames ev) e w cleared /\ fail m InvalidImage name cleared err after))
      (fun obj w => match code_shape ev w obj with
       | Some _ => succeed obj w
       | None => cleanup drop obj (reject (fail m NotCode name)) w
       end).

  Definition set_path d :=
    chain (empty_list m) (fun path =>
      cleanup drop path (name_write ns DictName d path_key (Some path))).

  Definition prepare_package name : effect W unit E :=
    chain (add_ref reg name) (fun obj w out after =>
      exists data, modules ops w obj = Some data /\
        cleanup drop obj (set_path (namespace_dict data)) w out after).

  Definition set_original d origin :=
    chain (match origin with
           | None => succeed (none_value ops)
           | Some bytes => decode_call (codec_ops ops) UTF8 None bytes
           end)
      (fun obj => cleanup drop obj (name_write ns DictName d original_key (Some obj))).

  Definition initialize name co origin :=
    chain (module_dict exec name) (fun d =>
      cleanup drop d (chain (run_module exec name co d) (fun obj =>
        chain (discard reg obj) (fun _ => set_original d origin)))).

  Definition load_code name origin (pkg : bool) co :=
    cleanup drop co
      (chain (if pkg then prepare_package name else succeed tt) (fun _ =>
         chain (initialize name co origin) (fun _ => succeed true))).

  Definition import_frozen (name : option O) : effect W bool E := fun w out after =>
    match name with
    | None => succeed false w out after
    | Some n => exists selected mid, choose n w selected mid /\
        match selected with
        | Absent => succeed false mid out after
        | Blocked why => reject (fail m why n) mid out after
        | Found data pkg origin =>
            chain (read_code n data) (load_code n origin pkg) mid out after
        end
    end.

  Definition import_bytes bytes :=
    chain (decode_name ns Intern bytes) (fun name =>
      cleanup drop name (import_frozen (Some name))).

  Definition load name :=
    chain (import_frozen (Some name)) (fun loaded =>
      if loaded then get_module reg name else succeed None).

  (* In the package prelude CPython stores a borrowed dictionary in d.
     Two error jumps reach the common Py_XDECREF(d) before the later
     module_dict_for_exec call has acquired a strong reference. Exclude
     these exact prefixes for the ordinary returning-client contract. *)
  Definition package_safe name w :=
    forall obj ready data,
      add_ref reg name w (Returned obj) ready -> modules ops ready obj = Some data ->
      forall e failed, ~ set_path (namespace_dict data) ready (Raised e) failed.

  Definition safe name w :=
    match name with
    | None => True
    | Some n => forall data pkg origin found co decoded,
        choose n w (Found data pkg origin) found ->
        read_code n data found (Returned co) decoded ->
        suitable exec decoded co /\ (pkg = true -> package_safe n decoded)
    end.

  Definition bytes_safe bytes w :=
    forall n mid, decode_name ns Intern bytes w (Returned n) mid -> safe (Some n) mid.

  Lemma not_found name w out after :
    (forall result mid, choose name w result mid -> result = Absent) ->
    import_frozen (Some name) w out after -> out = Returned false.
  Proof.
    intros Habsent (sel & mid & Hchoose & Hrun).
    rewrite (Habsent _ _ Hchoose) in Hrun. exact (proj1 Hrun).
  Qed.

  Lemma bad_name w out after :
    import_frozen (Some (none_value ops)) w out after -> out = Returned false /\ after = w.
  Proof.
    intros (sel & mid & Hchoose & Hrun). unfold choose in Hchoose.
    destruct (same reg (none_value ops) (none_value ops)); last congruence.
    destruct Hchoose as [-> ->]. exact Hrun.
  Qed.

  Lemma loaded name w after :
    import_frozen (Some name) w (Returned true) after ->
    exists data pkg origin selected co decoded,
      choose name w (Found data pkg origin) selected /\
      read_code name data selected (Returned co) decoded /\
      load_code name origin pkg co decoded (Returned true) after.
  Proof.
    intros ([] & mid & Hchoose & Hrun).
    - destruct Hrun as [H _]. discriminate.
    - destruct Hrun as (e & H & _). discriminate.
    - rewrite chain_returned in Hrun. destruct Hrun as (co & decoded & Hread & Hload).
      do 6 eexists. split; first exact Hchoose. split; eassumption.
  Qed.
End Frozen.
