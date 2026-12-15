From Stdlib Require Import ZArith List String Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Text Metadata Embedding.

Inductive argv_kind := WideInput | BytesInput.
Inductive action :=
| Command (source : text)
| ModuleName (name : text)
| Script (path : text)
| StandardInput.
Inductive early_exit := Informational | UsageError.
Inductive plan := Early (reason : early_exit) | Run (what : action) (argv : list text).

(* The argv here is the one selected by option processing. Execution
   can change argv[0] again, in particular during a module search. *)
Definition direct_plan (words : list text) : option plan :=
  match words with
  | [] => Some (Run StandardInput [[]])
  | first :: tail =>
      if bool_decide (first = ascii "-c") then
        match tail with
        | [] => Some (Early UsageError)
        | code :: args => Some (Run (Command (code ++ [10%Z])) (first :: args))
        end
      else if bool_decide (first = ascii "-m") then
        match tail with
        | [] => Some (Early UsageError)
        | name :: args => Some (Run (ModuleName name) (first :: args))
        end
      else if bool_decide (first = ascii "-") then Some (Run StandardInput words)
      else if bool_decide (first = ascii "-h" ∨ first = ascii "--help") then Some (Early Informational)
      else if bool_decide ((first = ascii "-V" ∨ first = ascii "--version") ∧ tail = []) then
        Some (Early Informational)
      else match first with
           | 45%Z :: _ => None
           | _ => Some (Run (Script first) words)
           end
  end.

Definition empty_paths := Paths None None None None None None None.

Lemma empty_paths_field key : field empty_paths key = None.
Proof. by destruct key. Qed.

Inductive outcome :=
| BeforeRun (reason : early_exit)
| AfterRun (requested : Z) (flush_failure interrupted : bool).

(* On Linux an unhandled interrupt normally terminates via SIGINT.
   130 describes the fallback if the signal path returns to the caller. *)
Definition code result : Z :=
  match result with
  | BeforeRun Informational => 0
  | BeforeRun UsageError => 2
  | AfterRun requested failed interrupted =>
      if interrupted then 130%Z else exit_code requested failed
  end.

Definition ran result := match result with BeforeRun _ => false | _ => true end.

Definition stopped {T I} result : mode T I := Dormant (ran result) empty_paths.

Record launcher (W T I F : Type) := Launcher {
  host : embedding W T I F;
  decode_locale : W -> text -> option text;
  other_options : W -> list text -> plan -> Prop;
  short_start : paths -> list text -> early_exit -> W -> W -> Prop;
  start_program : paths -> list text -> action -> list text -> W -> T -> I -> W -> Prop;
  run_program : action -> list text -> T -> I -> W -> Z -> W -> Prop;
  free_globals : W -> W -> Prop;
  keyboard_interrupt : W -> bool
}.
Arguments Launcher {W T I F} _ _ _ _ _ _ _ _.
Arguments host {W T I F} _.
Arguments decode_locale {W T I F} _.
Arguments other_options {W T I F} _.
Arguments short_start {W T I F} _.
Arguments start_program {W T I F} _.
Arguments run_program {W T I F} _.
Arguments free_globals {W T I F} _.
Arguments keyboard_interrupt {W T I F} _.

Section Main.
  Context {W T I F : Type}.
  Variable m : launcher W T I F.
  Implicit Types (w after : W) (args words : list text) (result : outcome).
  Local Notation system := (host m).

  Fixpoint decode_bytes w args : option (list text) :=
    match args with
    | [] => Some []
    | x :: xs =>
        match decode_locale m w x, decode_bytes w xs with
        | Some y, Some ys => Some (y :: ys)
        | _, _ => None
        end
    end.

  Definition decode kind w args :=
    match kind with WideInput => Some args | BytesInput => decode_bytes w args end.

  Definition select w words how :=
    match direct_plan (List.tl words) with
    | Some fixed => how = fixed
    | None => other_options m w words how
    end.

  Definition execute settings words how w result after :=
    match how, result with
    | Early reason, BeforeRun observed =>
        observed = reason /\ exists ready, short_start m settings words reason w ready /\
          free_globals m ready after
    | Run what argv, AfterRun requested failed interrupted =>
        exists t i active finished closed,
          start_program m settings words what argv w t i active /\
          consistent system (Online t i) active /\
          run_program m what argv t i active requested finished /\
          consistent system (Online t i) finished /\
          teardown system t i finished failed closed /\
          free_globals m closed after /\ interrupted = keyboard_interrupt m after
    | _, _ => False
    end.

  Definition program kind settings args w result after :=
    (exists words how, decode kind w args = Some words /\ select w words how /\
       execute settings words how w result after) /\
    path_state system after = empty_paths /\ consistent system (stopped result) after.

  Lemma bytes_equiv settings args w words result after :
    decode_bytes w args = Some words ->
    (program BytesInput settings args w result after <->
     program WideInput settings words w result after).
  Proof. intros Hdecode. by rewrite /program /decode Hdecode. Qed.

  Lemma cleared kind settings args w result after k :
    program kind settings args w result after ->
    field (path_state system after) k = None /\ flag IsInitialized (flags system after) = 0%Z.
  Proof.
    intros (_ & -> & Hflags & _). split; first apply empty_paths_field.
    rewrite Hflags. by destruct result.
  Qed.

  Lemma shortcut kind settings args w words reason result after :
    decode kind w args = Some words -> direct_plan (List.tl words) = Some (Early reason) ->
    program kind settings args w result after -> result = BeforeRun reason.
  Proof.
    intros Hdecode Hshort ((decoded & how & Hd & Hhow & Hrun) & _).
    rewrite Hdecode in Hd. injection Hd as <-.
    rewrite /select Hshort in Hhow. subst how.
    destruct result; last done. destruct Hrun as [-> _]. done.
  Qed.

  Lemma command kind settings args w name source tail result after :
    decode kind w args = Some (name :: ascii "-c" :: source :: tail) ->
    program kind settings args w result after ->
    exists requested failed interrupted t i active finished closed,
      result = AfterRun requested failed interrupted /\
      run_program m (Command (source ++ [10%Z])) (ascii "-c" :: tail) t i
        active requested finished /\
      teardown system t i finished failed closed /\
      free_globals m closed after /\ interrupted = keyboard_interrupt m after.
  Proof.
    intros Hdecode ((decoded & how & Hd & Hhow & Hrun) & _).
    rewrite Hdecode in Hd. injection Hd as <-.
    change (how = Run (Command (source ++ [10%Z])) (ascii "-c" :: tail)) in Hhow.
    subst how. destruct result as [why|requested failed interrupted]; first done.
    destruct Hrun as (t & i & active & finished & closed & _ & _ & Hrun & _ & Hrest).
    by exists requested, failed, interrupted, t, i, active, finished, closed.
  Qed.

  Lemma command_status kind settings args w name source tail result after expected :
    decode kind w args = Some (name :: ascii "-c" :: source :: tail) ->
    (forall t i active returned finished failed closed,
      run_program m (Command (source ++ [10%Z])) (ascii "-c" :: tail) t i active returned finished ->
      teardown system t i finished failed closed -> free_globals m closed after ->
      exit_code returned failed = expected /\ keyboard_interrupt m after = false) ->
    program kind settings args w result after -> code result = expected.
  Proof.
    intros Hdecode Hprogram Hrun.
    destruct (command _ _ _ _ _ _ _ _ _ Hdecode Hrun) as
      (ret & bad & int & t & i & active & finished & closed & -> & Hstep & Hstop & Hfree & ->).
    destruct (Hprogram _ _ _ _ _ _ _ Hstep Hstop Hfree) as [Hresult Hsignal].
    by rewrite /code Hsignal.
  Qed.
End Main.

Example options_end_at_command :
  direct_plan [ascii "-c";ascii "pass";ascii "-m";ascii "x"] =
    Some (Run (Command (ascii "pass" ++ [10%Z])) [ascii "-c";ascii "-m";ascii "x"]).
Proof. done. Qed.

Example override_status : code (AfterRun 37 true false) = 120%Z.
Proof. done. Qed.

Example signal_precedence : code (AfterRun 37 true true) = 130%Z.
Proof. done. Qed.
