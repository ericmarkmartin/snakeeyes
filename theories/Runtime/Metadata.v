From Stdlib Require Import ZArith List Ascii String Lia.
From SnakeEyes.Runtime Require Import Text.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition ascii (s : string) : text :=
  List.map (fun c => Z.of_nat (nat_of_ascii c)) (list_ascii_of_string s).

Inductive information := BuildInfo | Compiler | Copyright | Platform | Version.

(* These byte strings are build inputs, independent of a particular
   interpreter's mutable sys module. *)
Record build := Build {
  release : text;
  git_tag : text;
  git_branch : text;
  git_revision : text;
  build_date : text;
  build_time : text;
  compiler : text;
  copyright : text;
  platform : text;
  free_threaded : bool
}.

Definition identifier b :=
  let tag := git_tag b in
  let git := match tag with
             | [] => git_branch b
             | _ => if list_eq_dec Z.eq_dec tag (ascii "undefined") then git_branch b else tag
             end in
  match git with [] => ascii "main" | _ => git end.

Definition build_info b :=
  let rev := git_revision b in
  identifier b ++ (match rev with [] => [] | _ => ascii ":" ++ rev end) ++
  ascii ", " ++ firstn 20 (build_date b) ++ ascii ", " ++ firstn 9 (build_time b).

Definition version b :=
  firstn 80 (release b) ++
  (if free_threaded b then ascii " experimental free-threading build" else []) ++
  ascii " (" ++ firstn 80 (build_info b) ++ ascii ") " ++ firstn 80 (compiler b).

Definition constant b key :=
  match key with
  | BuildInfo => build_info b
  | Compiler => compiler b
  | Copyright => copyright b
  | Platform => platform b
  | Version => version b
  end.

Lemma version_initial b c tail :
  release b = c :: tail -> hd 0 (constant b Version) = c.
Proof. intros H. unfold constant, version. rewrite H. reflexivity. Qed.

(* The static version buffer has room for the three clipped fields,
   punctuation and terminator, including the optional build marker. *)
Lemma version_capacity b : (List.length (version b) < 300)%nat.
Proof.
  assert (Hmarker : (List.length (if free_threaded b then
    ascii " experimental free-threading build" else []) <= 34)%nat).
  { destruct (free_threaded b); compute; lia. }
  unfold version. rewrite !length_app, !length_firstn.
  change (List.length (ascii " (")) with 2%nat.
  change (List.length (ascii ") ")) with 2%nat. lia.
Qed.

Inductive path_key := SearchPath | Prefix | ExecPrefix | ProgramFullPath | ProgramName | PythonHome.

(* Optional fields also cover snapshots before initialization and unset
   values such as the Python home directory. *)
Record paths := Paths {
  explicit_path : option text;
  calculated_path : option text;
  prefix : option text;
  exec_prefix : option text;
  program_full_path : option text;
  program_name : option text;
  python_home : option text
}.

Definition field settings key :=
  match key with
  | SearchPath => match explicit_path settings with
                  | Some data => Some data
                  | None => calculated_path settings
                  end
  | Prefix => prefix settings
  | ExecPrefix => exec_prefix settings
  | ProgramFullPath => program_full_path settings
  | ProgramName => program_name settings
  | PythonHome => python_home settings
  end.

Definition initial settings key :=
  match field settings key with Some s => hd 0 s | None => 0 end.

Definition empty_paths := Paths None None None None None None None.

Lemma empty_field key : field empty_paths key = None.
Proof. destruct key; reflexivity. Qed.

Lemma path_override settings data :
  explicit_path settings = Some data -> field settings SearchPath = Some data.
Proof. unfold field. now intros ->. Qed.

Example explicit_empty_path :
  field (Paths (Some []) (Some [47]) None None None None None) SearchPath = Some [].
Proof. reflexivity. Qed.
