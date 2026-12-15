From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Codecs Dictionary Lookup Mutation Names Modules Weakrefs.

Record cache (W O P E : Type) := {
  module_ops : module_model W O P E;
  weak_ops : weak_model W O E;
  (* Initialized interpreter, with its modules mapping installed. *)
  table : W -> O;
  exact_dict : W -> O -> bool;
  same : forall x y : O, {x = y} + {x <> y};
  initializing_key : O;
  truth : O -> effect W bool E;
  wait : O -> effect W O E;
  trim : E -> W -> W -> Prop;
  unretained : W -> E -> W -> Prop
}.
Arguments module_ops {W O P E} _.
Arguments weak_ops {W O P E} _.
Arguments table {W O P E} _.
Arguments exact_dict {W O P E} _.
Arguments same {W O P E} _.
Arguments initializing_key {W O P E} _.
Arguments truth {W O P E} _.
Arguments wait {W O P E} _.
Arguments trim {W O P E} _.
Arguments unretained {W O P E} _.

Section Cache.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Let ops := module_ops m.
  Let ns := names ops.
  Let weak := weak_ops m.
  Local Notation drop := (release_value ops).

  Definition discard x : effect W unit E := cleanup drop x (succeed tt).

  (* PyMapping_GetOptionalItem has an exact-dict fast path. In particular
     it propagates a KeyError raised by a dictionary key comparison. *)
  Definition probe d name : effect W (option O) E := fun w =>
    if exact_dict m w d then lookup_value (dictionaries ns) d name w
    else optional_lookup (lookups ns) Item d name w.

  (* import_get_module temporarily retains the mapping around the call. *)
  Definition find name : effect W (option O) E := fun w =>
    cleanup drop (table m w) (probe (table m w) name) w.

  Definition initializing obj : effect W bool E :=
    chain (optional_lookup (lookups ns) Attribute obj (key_for ops ModuleSpec))
      (fun spec => match spec with
       | None => succeed false
       | Some s => cleanup drop s
           (chain (optional_lookup (lookups ns) Attribute s (initializing_key m))
             (fun value => match value with
              | None => succeed false
              | Some v => cleanup drop v (truth m v)
              end))
       end).

  Definition ensure_initialized name obj : effect W unit E :=
    chain (initializing obj) (fun needed =>
      if needed then chain (wait m name) discard else succeed tt).

  (* The second read can see another entry even in a single thread.
     Looking up __spec__ itself may execute arbitrary Python. *)
  Definition recheck obj (checked : option O) : effect W (option O) E :=
    match checked with
    | None => cleanup drop obj (succeed None)
    | Some x =>
        match same m x obj with
        | left _ => cleanup drop x (succeed (Some obj))
        | right _ => chain (discard x) (fun _ => cleanup drop obj (succeed None))
        end
    end.

  Definition confirm name obj : effect W (option O) E := fun w out after =>
    exists mid,
      chain (ensure_initialized name obj) (fun _ => chain (find name) (recheck obj)) w out mid /\
      match out with
      | Returned _ => after = mid
      | Raised e => exists released, drop obj (Some e) mid released /\ trim m e released after
      end.

  Definition get_module name : effect W (option O) E :=
    chain (find name) (fun hit => match hit with
      | None => succeed None
      | Some x => match same m x (none_value ops) with
                  | left _ => succeed (Some x)
                  | right _ => confirm name x
                  end
      end).

  Definition insert d name obj : effect W O E := fun w out after =>
    exists status mid, write_call (writes ns) ItemWrite d name (Some obj) w status mid /\
      match status with
      | Returned _ => out = Returned obj /\ after = mid
      | Raised e => out = Raised e /\ drop obj (Some e) mid after
      end.

  Definition create d name := chain (new_named ops name) (insert d name).

  Definition add_ref name : effect W O E := fun w =>
    let d := table m w in
    chain (probe d name) (fun hit mid =>
      match hit with
      | None => create d name mid
      | Some x => match modules ops mid x with
                  | Some _ => succeed x mid
                  | None => chain (discard x) (fun _ => create d name) mid
                  end
      end) w.

  (* Drop the temporary module reference after creating a weak reference,
     then try to reacquire it. An arbitrary mapping may ignore a write. *)
  Definition borrow_module obj : effect W O E :=
    chain (cleanup drop obj (make_weak weak WeakRef obj None)) (fun ref =>
      chain (cleanup drop ref (read_weak weak AcquireTarget ref)) (fun target =>
        match target with
        | None => reject (unretained m)
        | Some x => fun w out after =>
            x = obj /\ cleanup drop x (succeed x) w out after
        end)).

  Definition add_module name := chain (add_ref name) borrow_module.

  Definition add_bytes (strong : bool) bytes :=
    chain (decode_call (codec_ops ops) UTF8 None bytes)
      (fun name => cleanup drop name (if strong then add_ref name else add_module name)).

  Definition get_or_add name :=
    chain (get_module name) (fun hit =>
      match hit with Some x => succeed x | None => add_module name end).

  Lemma missed name w after :
    find name w (Returned None) after -> get_module name w (Returned None) after.
  Proof.
    intros H. unfold get_module. apply chain_returned. exists None, after. auto.
    split; first done. split; done.
  Qed.

  Lemma stored_none name w out after :
    (forall r mid, find name w r mid -> r = Returned (Some (none_value ops)) /\ mid = w) ->
    get_module name w out after -> out = Returned (Some (none_value ops)) /\ after = w.
  Proof.
    intros Hfind (r & mid & H & Hnext). destruct (Hfind _ _ H) as [-> ->]. simpl in Hnext.
    destruct (same m (none_value ops) (none_value ops)); [exact Hnext|congruence].
  Qed.

  Lemma replaced obj x w out after :
    x <> obj -> recheck obj (Some x) w out after ->
    out = Returned None /\ exists mid, drop x None w mid /\ drop obj None mid after.
  Proof.
    intros Hneq. unfold recheck. destruct (same m x obj); first congruence.
    intros (r & mid & (first & [-> ->] & Hx) & Hnext). simpl in Hnext.
    destruct Hnext as (last & [-> ->] & Hobj). split; first done. exists mid. done.
  Qed.

  Lemma revalidated name w obj after :
    obj <> none_value ops -> get_module name w (Returned (Some obj)) after ->
    exists hit ready checked,
      find name w (Returned (Some obj)) hit /\
      ensure_initialized name obj hit (Returned tt) ready /\
      find name ready (Returned (Some obj)) checked /\
      drop obj None checked after.
  Proof.
    intros Hnone. unfold get_module. rewrite chain_returned.
    intros ([x|] & hit & Hhit & Hnext); last by destruct Hnext as [H _]; discriminate.
    destruct (same m x (none_value ops)) as [->|Hneq].
    - destruct Hnext as [H _]. congruence.
    - destruct Hnext as (mid & Hcheck & ->). rewrite chain_returned in Hcheck.
      destruct Hcheck as ([] & ready & Hready & Hfound). rewrite chain_returned in Hfound.
      destruct Hfound as ([y|] & checked & Hchecked & Hresult).
      + destruct (same m y x) as [->|Hdiff].
        * unfold recheck in Hresult. destruct (same m x x); last congruence.
          destruct Hresult as (last & [H ->] & Hdrop). injection H as ->.
          exists hit, ready, checked. auto.
        * destruct (replaced _ _ _ _ _ Hdiff Hresult) as [H _]. discriminate.
      + destruct Hresult as (last & [H _] & _). discriminate.
  Qed.

  Lemma resident name w obj data out after :
    modules ops w obj = Some data ->
    (forall r mid, probe (table m w) name w r mid -> r = Returned (Some obj) /\ mid = w) ->
    add_ref name w out after -> out = Returned obj /\ after = w.
  Proof.
    intros Hmodule Hprobe (r & mid & H & Hnext). destruct (Hprobe _ _ H) as [-> ->].
    simpl in Hnext. rewrite Hmodule in Hnext. exact Hnext.
  Qed.

  Lemma borrowed_identity obj w x after :
    borrow_module obj w (Returned x) after -> x = obj.
  Proof.
    unfold borrow_module. rewrite chain_returned.
    intros (ref & mid & Hweak & Hget). rewrite chain_returned in Hget.
    destruct Hget as ([y|] & done & Hread & Htarget).
    - destruct Htarget as (-> & last & [H _] & _). congruence.
    - destruct Htarget as (e & H & _). discriminate.
  Qed.
End Cache.
