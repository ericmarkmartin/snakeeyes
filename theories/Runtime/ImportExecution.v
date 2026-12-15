From Stdlib Require Import List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Lookup Mutation Names Modules
  FrameScopes Evaluation ImportCache Compilation.
Require SnakeEyes.Runtime.SourceLine.
Import ListNotations.

(* On failure a cleanup can replace the exception. Successful values and
   the world immediately after a successful action are left untouched. *)
Definition on_failure {W X E} (action : effect W X E)
    (recover : E -> W -> E -> W -> Prop) : effect W X E := fun w out after =>
  exists result mid, action w result mid /\
    match result with
    | Returned x => out = Returned x /\ after = mid
    | Raised original => exists e, out = Raised e /\ recover original mid e after
    end.

Lemma on_failure_returned {W X E} (action : effect W X E) recover w x after :
  on_failure action recover w (Returned x) after <-> action w (Returned x) after.
Proof.
  split.
  - intros ([y|e] & mid & Hrun & H); last by destruct H as (ex & H & _); discriminate.
    destruct H as [H ->]. injection H as ->. done.
  - intros H. exists (Returned x), after. auto.
Qed.

Record execution_model (W A O P E : Type) := {
  registry : cache W O P E;
  engine : evaluator W A O E;
  tables : table_model W O E;
  builtins_key : O;
  (* Remove without producing a value. Exact-dict absence is success. *)
  pop : O -> O -> effect W unit E;
  chain_error : E -> E -> W -> E -> W -> Prop;
  external : effect W O E;
  filename_of : W -> O -> O;
  sourcefile : O -> O -> effect W O E;
  fix_up : O -> O -> O -> O -> option O -> effect W O E;
  missing_module : O -> W -> E -> W -> Prop
}.
Arguments registry {W A O P E} _.
Arguments engine {W A O P E} _.
Arguments tables {W A O P E} _.
Arguments builtins_key {W A O P E} _.
Arguments pop {W A O P E} _.
Arguments chain_error {W A O P E} _.
Arguments external {W A O P E} _.
Arguments filename_of {W A O P E} _.
Arguments sourcefile {W A O P E} _.
Arguments fix_up {W A O P E} _.
Arguments missing_module {W A O P E} _.

Section Execution.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Let reg := registry m.
  Let env := frames (engine m).
  Let ops := module_ops reg.
  Let ns := names ops.
  Local Notation drop := (release_value ops).

  Definition suitable w co :=
    exists n, code_shape (engine m) w co = Some (Shape n 0).

  Definition delete name : effect W unit E := fun w out after =>
    let d := table reg w in
    if exact_dict reg w d then pop m d name w out after
    else exists result mid,
      write_call (writes ns) ItemWrite d name None w result mid /\
      match result with
      | Returned _ => out = Returned tt /\ after = mid
      | Raised e => if is_missing (lookups ns) Item e
                    then out = Returned tt /\ clear_missing (lookups ns) e mid after
                    else out = Raised e /\ after = mid
      end.

  Definition remove name original w err after :=
    exists result mid, delete name w result mid /\
      match result with
      | Returned _ => err = original /\ after = mid
      | Raised e => chain_error m original e mid err after
      end.

  Definition ensure_builtins d :=
    chain (key_call (tables m) (ContainsKey Dictionary) d (builtins_key m))
      (fun found w =>
        if found then succeed tt w
        else write_call (writes ns) DictWrite d (builtins_key m)
          (Some (builtins env w (current env w))) w).

  (* Existing modules reuse their dictionary. Builtins insertion precedes
     importlib fixup. Its failure removes the cache entry before dropping
     the temporary module reference. *)
  Definition module_dict name : effect W O E :=
    chain (add_ref reg name) (fun obj w out after =>
      exists data, modules ops w obj = Some data /\
        let d := namespace_dict data in
        cleanup drop obj (on_failure
          (chain (ensure_builtins d) (fun _ => succeed d)) (remove name)) w out after).

  Definition refresh name : effect W O E :=
    chain (find reg name) (fun found =>
      match found with
      | Some x => succeed x
      | None => reject (missing_module m name)
      end).

  Definition run_module name co d :=
    chain (on_failure (eval_code (engine m) (Env co d (Some d))) (remove name))
      (fun result => chain (discard reg result) (fun _ => refresh name)).

  Definition selected_path w co (path : option O) :=
    match path with Some path => path | None => filename_of m w co end.

  Definition using_external (invoke : O -> effect W O E) :=
    chain (external m) (fun x => cleanup drop x (invoke x)).

  (* Failure while loading _bootstrap_external or fixing metadata does
     not use remove_module. The retained dictionary is released anyway. *)
  Definition exec_object name co path cached : effect W O E :=
    chain (module_dict name) (fun d w =>
      cleanup drop d
        (chain (using_external (fun ext =>
                  fix_up m ext d name (selected_path w co path) cached))
          (fun value => chain (discard reg value) (fun _ => run_module name co d))) w).

  Definition decode_path (bytes : option text) : effect W (option O) E :=
    match bytes with
    | None => succeed None
    | Some raw => present (decode_call (codec_ops ops) Filesystem None raw)
    end.

  Definition source_path path cached : effect W (option O) E :=
    match path, cached with
    | None, Some c => fun w out after => exists result, out = Returned result /\
        SourceLine.quiet (clear env) (using_external (fun ext => sourcefile m ext c))
          w result after
    | _, _ => decode_path path
    end.

  Definition drop_opt (x : option O) err w after :=
    match x with None => after = w | Some obj => drop obj err w after end.

  (* Decode name, compiled path, then source path. Release name, source
     path, then compiled path even after a partially completed decode. *)
  Definition decode_inputs name path cached :=
    chain (decode_call (codec_ops ops) UTF8 None name) (fun n =>
      chain (on_failure (decode_path cached)
               (fun e w err after => e = err /\ drop n (Some e) w after)) (fun c =>
        chain (on_failure (source_path path c)
                 (fun e w err after => e = err /\
                   exists mid, drop n (Some e) w mid /\ drop_opt c (Some e) mid after))
              (fun p => succeed (n,p,c)))).

  Definition exec_bytes name co path cached :=
    chain (decode_inputs name path cached) (fun args =>
      let '(n,p,c) := args in
      cleanup drop_opt c (cleanup drop_opt p (cleanup drop n (exec_object n co p c)))).

  Definition publish {T} (compiler : compiler W A O E T) source name :=
    chain (compile compiler source name (Some ModuleInput))
      (fun co => cleanup (release (frames (evaluator_model compiler))) co
        (exec_bytes name co None None)).

  Lemma compiled_ready {T} (compiler : compiler W A O E T) source name w co mid :
    evaluator_model compiler = engine m ->
    compile compiler source name (Some ModuleInput) w (Returned co) mid ->
    suitable mid co.
  Proof.
    intros Heq Hrun. destruct (accepted _ _ _ _ _ _ _ Hrun) as
      (kind & path & decoded & before & _ & _ & _ & _ & _ & Hshape).
    exists 0%nat. by rewrite -Heq.
  Qed.

  Lemma returns_cached name co d w obj after :
    run_module name co d w (Returned obj) after ->
    exists value evaluated released,
      eval_code (engine m) (Env co d (Some d)) w (Returned value) evaluated /\
      drop value None evaluated released /\
      find reg name released (Returned (Some obj)) after.
  Proof.
    unfold run_module. rewrite chain_returned.
    intros (value & evaluated & Hrun & Hget). apply on_failure_returned in Hrun.
    rewrite chain_returned in Hget. destruct Hget as ([] & released & Hdrop & Hrefresh).
    destruct Hdrop as (mid & [_ ->] & Hdrop). unfold refresh in Hrefresh.
    rewrite chain_returned in Hrefresh. destruct Hrefresh as ([y|] & last & Hfind & Hresult).
    - destruct Hresult as [H ->]. injection H as ->. exists value, evaluated, released. auto.
    - destruct Hresult as (e & H & _). discriminate.
  Qed.

  Lemma inferred_failure c w out after :
    source_path None (Some c) w out after ->
    (out = Returned None /\ exists e mid,
       using_external (fun ext => sourcefile m ext c) w (Raised e) mid /\ clear env e mid after) \/
    exists x, out = Returned (Some x) /\
       using_external (fun ext => sourcefile m ext c) w (Returned x) after.
  Proof. intros ([x|] & -> & H); [right; by exists x|by left]. Qed.
End Execution.
