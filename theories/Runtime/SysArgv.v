From Stdlib Require Import String List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Metadata WideText Indexed
  Collections SysObjects.
Import ListNotations.
Local Open Scope Z_scope.

(* The C binding passes exactly the strings read by the implementation.
   A nonpositive count and a null array both contribute zero strings. *)
Definition normalize (input : list text) := match input with [] => [[]] | _ => input end.
Definition first (input : list text) := hd [] input.

Record filesystem := Paths {
  cwd : option text;
  readlink : text -> option text;
  realpath : text -> option text
}.

Fixpoint last_sep (s : text) : text :=
  match s with
  | [] => []
  | c :: rest => if c =? 47 then s else last_sep rest
  end.

(* Keep the separator for joining a relative link target. Drop it for
   the returned directory unless that would turn "/" into "". *)
Definition directory (path : text) :=
  match last_sep (rev path) with
  | [] => []
  | [c] => [c]
  | _ :: rest => rev rest
  end.

Definition follow (path target : text) :=
  match target with
  | [] => path
  | 47 :: _ => target
  | _ => if existsb (Z.eqb 47) target then rev (last_sep (rev path)) ++ target else path
  end.

Definition script_path fs arg :=
  let expanded := match readlink fs arg with
                  | None => arg | Some target => follow arg target end in
  match realpath fs expanded with
  | Some absolute => directory absolute
  | None => directory expanded
  end.

(* POSIX profile of _PyPathConfig_ComputeSysPath0. Deleted cwd with
   "-m" means there is no insertion, distinct from inserting "". *)
Definition path0 fs arg :=
  match arg with
  | [45;109] => cwd fs
  | [45;99] | [] => Some []
  | _ => Some (script_path fs arg)
  end.

Example rooted : directory (ascii "/x") = ascii "/".
Proof. reflexivity. Qed.
Example indirect : follow (ascii "/p/main") (ascii "s/target") = ascii "/p/s/target".
Proof. reflexivity. Qed.
Example missing : path0 (Paths None (fun _ => None) (fun _ => None)) (ascii "s/file") =
  Some (ascii "s").
Proof. reflexivity. Qed.
Example module_no_cwd : path0 (Paths None (fun _ => None) (fun _ => None)) (ascii "-m") = None.
Proof. reflexivity. Qed.

Inductive choice := Default | Explicit (update : bool).
Inductive stage := MakeArguments | SetArguments | ComputePath | LookupPath | InsertPath.

(* These failure outputs describe the point at which Py_FatalError
   would be invoked. They are never ordinary returns to a C caller. *)
Definition at_stage {W A E} (where_ : stage) (action : effect W A E) :
    effect W A (stage * E) := fun w out after =>
  match out with
  | Returned x => action w (Returned x) after
  | Raised (why,e) => why = where_ /\ action w (Raised e) after
  end.

Record argv_model (W O E : Type) := {
  sys : system W O E;
  wide : wide_model W O E;
  isolated : W -> bool;
  files : W -> filesystem;
  path_key : O;
  make_list : list text -> effect W O E;
  wrong_path : W -> E -> W -> Prop
}.
Arguments sys {W O E} _.
Arguments wide {W O E} _.
Arguments isolated {W O E} _.
Arguments files {W O E} _.
Arguments path_key {W O E} _.
Arguments make_list {W O E} _.
Arguments wrong_path {W O E} _.

Section Arguments.
  Context {W O E : Type}.
  Variable m : argv_model W O E.
  Let data := sys m.
  Let lists := arrays (storage data).
  Let tm := strings (wide m).
  Local Notation status := (effect W unit (stage * E)).
  Local Notation drop := (SysObjects.release data).

  Definition updating which w :=
    match which with Default => negb (isolated m w) | Explicit flag => flag end.

  Definition arguments input : effect W O E := fun w out after =>
    make_list m input w out after /\
    match out with
    | Returned x => exists refs, contents lists ListPayload after x = Some refs /\
        Forall2 (string_view tm after) refs input
    | Raised _ => True
    end.

  Definition install input : status :=
    chain (at_stage MakeArguments (arguments (normalize input))) (fun av =>
      at_stage SetArguments (cleanup drop av (set_object data (ascii "argv") (Some av)))).

  (* Only the successful path decrements its temporaries here.
     A path update failure terminates directly in the caller. *)
  Definition returned_drop x (action : status) : status := fun w out after =>
    match out with
    | Returned _ => exists mid, action w out mid /\ drop x None mid after
    | Raised _ => action w out after
    end.

  Definition insert path obj : effect W unit E := fun w =>
    match contents lists ListPayload w path with
    | Some xs => array_insert lists path xs w 0 obj
    | None => reject (wrong_path m) w
    end.

  Definition prepend obj : status :=
    returned_drop obj (chain (at_stage LookupPath (lookup data (path_key m))) (fun found =>
      match found with
      | None => succeed tt
      | Some path => returned_drop path (at_stage InsertPath (insert path obj))
      end)).

  Definition update input : status := fun w =>
    match path0 (files m w) (first input) with
    | None => succeed tt w
    | Some s => chain (at_stage ComputePath (from_text (wide m) s)) prepend w
    end.

  (* Py_IsolatedFlag is read before the argv assignment. The filesystem
     and sys.path are observed after the assignment's callbacks. *)
  Definition set_argv which input : status := fun w =>
    if updating which w then chain (install input) (fun _ => update input) w
    else install input w.

  Definition returning which input w :=
    forall issue after, ~ set_argv which input w (Raised issue) after.

  Lemma no_path input : set_argv (Explicit false) input = install input.
  Proof. reflexivity. Qed.

  Lemma isolated_call input w :
    isolated m w = true -> set_argv Default input w = install input w.
  Proof. intros H. unfold set_argv, updating. by rewrite H. Qed.

  Lemma ready input w after :
    install input w (Returned tt) after ->
    exists av refs created written,
      contents lists ListPayload created av = Some refs /\
      Forall2 (string_view tm created) refs (normalize input) /\
      set_object data (ascii "argv") (Some av) created (Returned tt) written /\
      drop av None written after.
  Proof.
    unfold install. rewrite chain_returned.
    intros (av & created & [_ (refs & Hcontents & Hall)] & written & Hset & Hdrop).
    by exists av, refs, created, written.
  Qed.

  Lemma prepended path obj xs w after :
    contents lists ListPayload w path = Some xs ->
    insert path obj w (Returned tt) after ->
    contents lists ListPayload after path = Some (obj :: xs).
  Proof.
    intros Hxs. unfold insert. rewrite Hxs. intros H. inversion H as [? [_ Hitems]|]; subst.
    destruct xs; exact Hitems.
  Qed.

  Lemma inactive_path input w out after :
    path0 (files m w) (first input) = None ->
    update input w out after -> out = Returned tt /\ after = w.
  Proof. intros H. unfold update. by rewrite H. Qed.
End Arguments.
