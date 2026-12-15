From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Traceback FrameScopes VectorArguments.
Local Open Scope Z_scope.

Record environment (O : Type) := Env {
  compiled : O;
  global_dict : O;
  local_map : option O
}.
Arguments Env {O} _ _ _.
Arguments compiled {O} _.
Arguments global_dict {O} _.
Arguments local_map {O} _.

Definition locals {O} (env : environment O) :=
  match local_map env with Some x => x | None => global_dict env end.

Record parameters (O : Type) := Params {
  arguments : vector_args O;
  defaults : list O;
  keyword_defaults : option O;
  closure : option O
}.
Arguments Params {O} _ _ _ _.
Arguments arguments {O} _.
Arguments defaults {O} _.
Arguments keyword_defaults {O} _.
Arguments closure {O} _.

Definition empty {O} : parameters O := Params (VectorArgs [] []) [] None None.

(* The legacy call takes alternating keyword names and values, unlike
   vectorcall's contiguous array of values and separate name tuple. *)
Fixpoint interleave {O} (kvs : list (O * O)) : list O :=
  match kvs with
  | [] => []
  | (k,v) :: rest => k :: v :: interleave rest
  end.

Lemma interleave_length {O} (kvs : list (O * O)) :
  length (interleave kvs) = (2 * length kvs)%nat.
Proof. induction kvs as [|[k v] tail IH]; simpl; lia. Qed.

Lemma keyword_repacked {O} (args : vector_args O) (i : nat) k v :
  vector_keywords args !! i = Some (k,v) ->
  interleave (vector_keywords args) !! (2*i)%nat = Some k /\
  interleave (vector_keywords args) !! (2*i+1)%nat = Some v /\
  vector_keys args !! i = Some k /\
  vector_values args !! (positional_count args + i)%nat = Some v.
Proof.
  intros Hi. split; [|split; last by apply keyword_position].
  all: revert i Hi; induction (vector_keywords args) as [|[key val] kvs IH];
       intros [|i] Hi; try discriminate; try (injection Hi as -> ->; done).
  - replace (2 * S i)%nat with (S (S (2 * i))) by lia. by apply IH.
  - replace (2 * S i + 1)%nat with (S (S (2 * i + 1))) by lia. by apply IH.
Qed.

(* CPython computes (argcount + kwcount) and (2*i+1) as signed C ints.
   A binding supplies its own limit and proves that the storage fits. *)
Definition safe_counts {O} maximum (p : parameters O) :=
  Z.of_nat (length (vector_values (arguments p))) <= maximum /\
  Z.of_nat (2 * length (vector_keywords (arguments p))) <= maximum + 1 /\
  Z.of_nat (length (defaults p)) <= maximum.

Lemma safe_keyword_offsets {O} maximum (p : parameters O) (i : nat) k v :
  safe_counts maximum p -> vector_keywords (arguments p) !! i = Some (k,v) ->
  Z.of_nat (2*i+1) <= maximum /\
  Z.of_nat (positional_count (arguments p)+i) <= maximum.
Proof.
  intros [Htotal [Hpairs _]] Hi. apply lookup_lt_Some in Hi.
  unfold positional_count. rewrite /vector_values length_app length_fmap in Htotal. lia.
Qed.

Record shape := Shape {
  positional_slots : nat;
  free_variables : nat
}.

Record descriptor (O : Type) := Constructor {
  body : O;
  globals_object : O;
  builtins_object : O;
  positional_defaults : option O;
  named_defaults : option O;
  closed_over : option O
}.
Arguments Constructor {O} _ _ _ _ _ _.

Record evaluator (W A O E : Type) := {
  frames : scopes W A O E;
  code_shape : W -> O -> option shape;
  dictionary : W -> O -> Prop;
  mapping : W -> O -> Prop;
  cells : W -> O -> nat -> Prop;
  (* Borrowed dictionary lookup can invoke a colliding key's equality. *)
  find_builtins : O -> effect W (option O) E;
  module_dict : W -> O -> option O;
  make_defaults : list O -> effect W O E;
  make_names : nat -> effect W O E;
  (* The binding owns this temporary allocation until free_vector. *)
  reserve_vector : nat -> W -> bool -> W -> Prop;
  populate : O -> list O -> list O -> W -> W -> Prop;
  free_vector : nat -> W -> W -> Prop;
  construct : descriptor O -> effect W O E;
  (* Push and initialize a frame, including argument binding and any
     errors before the evaluator itself can run. *)
  prepare : O -> O -> vector_args O -> option O -> effect W A E;
  (* Common dispatch point for the interpreter or its evaluation hook. *)
  dispatch : A -> Z -> option E -> effect W O E;
  activation : W -> O -> option A;
  executable : W -> A -> Z -> option E -> Prop
}.
Arguments frames {W A O E} _.
Arguments code_shape {W A O E} _.
Arguments dictionary {W A O E} _.
Arguments mapping {W A O E} _.
Arguments cells {W A O E} _.
Arguments find_builtins {W A O E} _.
Arguments module_dict {W A O E} _.
Arguments make_defaults {W A O E} _.
Arguments make_names {W A O E} _.
Arguments reserve_vector {W A O E} _.
Arguments populate {W A O E} _.
Arguments free_vector {W A O E} _.
Arguments construct {W A O E} _.
Arguments prepare {W A O E} _.
Arguments dispatch {W A O E} _.
Arguments activation {W A O E} _.
Arguments executable {W A O E} _.

Section Evaluate.
  Context {W A O E : Type}.
  Variable m : evaluator W A O E.
  Local Notation drop := (release (frames m)).

  Definition valid w env p :=
    dictionary m w (global_dict env) /\ mapping m w (locals env) /\
    (match keyword_defaults p with None => True | Some d => dictionary m w d end) /\
    exists layout, code_shape m w (compiled env) = Some layout /\
    (length (defaults p) <= positional_slots layout)%nat /\
    match closure p with
    | None => free_variables layout = 0%nat
    | Some c => cells m w c (free_variables layout)
    end.

  Definition selected w (obj : option O) :=
    match obj with
    | None => lookup (frames m) Builtins w
    | Some b => Some (default b (module_dict m w b))
    end.

  Definition resolve g : effect W O E :=
    chain (find_builtins m g) (fun result w =>
      succeed (match result with
               | None => builtins (frames m) w (current (frames m) w)
               | Some b => default b (module_dict m w b)
               end) w).

  Lemma resolved g w b after :
    resolve g w (Returned b) after <->
    exists obj, find_builtins m g w (Returned obj) after /\ selected after obj = Some b.
  Proof.
    unfold resolve. rewrite chain_returned. split.
    - intros (obj & mid & Hget & Heq & ->). injection Heq as ->. exists obj.
      split; first done. by destruct obj.
    - intros (obj & Hget & Hselect). exists obj, after. split; first done.
      unfold succeed. split; last done. destruct obj; simpl in Hselect; congruence.
  Qed.

  Definition invoke desc ns args names : effect W O E :=
    chain (construct m desc) (fun fn =>
      cleanup drop fn (chain (prepare m fn ns args names) (fun a => dispatch m a 0 None))).

  Definition eval_code env : effect W O E :=
    chain (resolve (global_dict env)) (fun b =>
      invoke (Constructor (compiled env) (global_dict env) b None None None)
        (locals env) (arguments empty) None).

  Lemma default_locals co g :
    eval_code (Env co g None) = eval_code (Env co g (Some g)).
  Proof. reflexivity. Qed.

  Lemma evaluated env w obj after :
    eval_code env w (Returned obj) after ->
    exists b fn a found created ready done,
      resolve (global_dict env) w (Returned b) found /\
      construct m (Constructor (compiled env) (global_dict env) b None None None)
        found (Returned fn) created /\
      prepare m fn (locals env) (arguments empty) None created (Returned a) ready /\
      dispatch m a 0 None ready (Returned obj) done /\
      drop fn None done after.
  Proof.
    unfold eval_code. rewrite chain_returned. intros (b & found & Hb & Hinvoke).
    unfold invoke in Hinvoke. rewrite chain_returned in Hinvoke.
    destruct Hinvoke as (fn & created & Hfn & done & Heval & Hdrop).
    rewrite chain_returned in Heval. destruct Heval as (a & ready & Hready & Hrun).
    exists b, fn, a, found, created, ready, done. auto.
  Qed.

  (* An ordinary evaluation has a non-null result on success. The legacy
     extended entry also has a null result without a pending exception
     when the temporary keyword vector allocation fails. *)
  Definition present (action : effect W O E) : effect W (option O) E :=
    chain action (fun v => succeed (Some v)).

  Definition with_vector args names (action : effect W O E) : effect W (option O) E :=
    let n := length (vector_values args) in
    fun w out after => exists ok allocated,
      reserve_vector m n w ok allocated /\
      if ok then exists ready released,
        populate m names (vector_keys args) (vector_values args) allocated ready /\
        cleanup drop names (present action) ready out released /\
        free_vector m n released after
      else cleanup drop names (succeed None) allocated out after.

  Definition extended_body env p defs b : effect W (option O) E :=
    let args := arguments p in
    let run := invoke (Constructor (compiled env) (global_dict env) b (Some defs)
                         (keyword_defaults p) (closure p)) (locals env) args in
    match vector_keywords args with
    | [] => present (run None)
    | _ :: _ => chain (make_names m (length (vector_keys args)))
                      (fun names => with_vector args names (run (Some names)))
    end.

  Definition eval_extended env p : effect W (option O) E :=
    chain (make_defaults m (defaults p)) (fun defs =>
      cleanup drop defs (chain (resolve (global_dict env)) (extended_body env p defs))).

  Lemma present_nonnull action w after :
    ~ present action w (Returned None) after.
  Proof. unfold present. rewrite chain_returned. intros (obj & mid & H & Heq & _). discriminate. Qed.

  Lemma null_without_error env p w after :
    eval_extended env p w (Returned None) after ->
    vector_keywords (arguments p) <> [] /\
    exists before failed,
      reserve_vector m (length (vector_values (arguments p))) before false failed.
  Proof.
    unfold eval_extended. rewrite chain_returned.
    intros (defs & made & Hmade & mid & Hbody & Hdrop).
    rewrite chain_returned in Hbody. destruct Hbody as (b & found & Hget & Hrun).
    unfold extended_body in Hrun. destruct (vector_keywords (arguments p)) as [|pair kws].
    - exfalso. exact (present_nonnull _ _ _ Hrun).
    - split; first discriminate. rewrite chain_returned in Hrun.
      destruct Hrun as (names & before & Hnames & ok & allocated & Hreserve & Hrest).
      destruct ok; last by exists before, allocated.
      destruct Hrest as (ready & released & Hfill & (done & Hpresent & _) & Hfree).
      exfalso. exact (present_nonnull _ _ _ Hpresent).
  Qed.

  (* Entering an arbitrary frame object can violate the evaluator's
     invariants. The runtime must grant entry for this exact activation,
     flag and pending exception. A nonzero flag injects that exception. *)
  Definition may_enter w f a flag err :=
    activation m w f = Some a /\ executable m w a flag err /\
    match err with None => flag = 0 | Some _ => flag <> 0 end.

  Definition eval_frame a := dispatch m a 0 None.
  Definition eval_frame_ex a flag err := dispatch m a flag err.

  Lemma resume a : eval_frame_ex a 0 None = eval_frame a.
  Proof. reflexivity. Qed.
End Evaluate.
