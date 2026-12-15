From Stdlib Require Import ZArith String List ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects ThreadIdentity Threads ThreadAPI Text Metadata.
Require SnakeEyes.Runtime.StructSequence.
Import ListNotations.

Inductive identity_kind := ThreadIdent | KernelID.
Inductive stack_result := Accepted | InvalidSize | Unsupported.

(* These two numbers are observations of one live worker generation.
   Neither can reconstruct its lifetime or its Python thread-state ID. *)
Record native_threads (W Native I : Type) := NativeThreads {
  initialized : W -> bool;
  initialize : W -> W -> Prop;
  identity : worker_id Native -> identity_kind -> Z;
  stack_setting : W -> I -> Z;
  custom_stacks : bool;
  validate_stack : I -> Z -> W -> bool -> Prop;
  update_stack : I -> Z -> W -> W -> Prop
}.
Arguments NativeThreads {W Native I} _ _ _ _ _ _ _.
Arguments initialized {W Native I} _.
Arguments initialize {W Native I} _.
Arguments identity {W Native I} _.
Arguments stack_setting {W Native I} _.
Arguments custom_stacks {W Native I} _.
Arguments validate_stack {W Native I} _.
Arguments update_stack {W Native I} _.

Definition stack_code status : Z :=
  match status with Accepted => 0 | InvalidSize => -1 | Unsupported => -2 end.

(* Pthreads impose a 32 KiB lower bound and can require a larger
   platform minimum. The latter and attribute validation can fail. *)
Definition pthread_stack {W I Native} (ops : native_threads W Native I) i size w status :=
  if Z.eqb size 0 then status = Accepted
  else if custom_stacks ops then
    if (size <? 32768)%Z then status = InvalidSize
    else exists valid, validate_stack ops i size w valid /\
      status = if valid then Accepted else InvalidSize
  else status = Unsupported.

Section Operations.
  Context {W I : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : native_threads W Native I.
  Implicit Types (t : T) (i : I) (w after : W) (size : Z) (status : stack_result).

  Definition on_worker w := active_worker (native_workers (schedule_of model w)) worker.

  Definition init_step w after :=
    on_worker after /\ initialized ops after = true /\
      if initialized ops w then after = w else initialize ops w after.

  Lemma init_idempotent w mid after :
    init_step w mid -> init_step mid after -> after = mid.
  Proof. intros (_ & Hon & _) (_ & _ & Hstep). by rewrite Hon in Hstep. Qed.

  Definition set_stack_step t i w size status after :=
    pthread_stack ops i size w status /\ attached_thread model worker t i after /\
    match status with
    | Accepted => update_stack ops i size w after /\ stack_setting ops after i = size /\
        (forall j, i <> j -> stack_setting ops after j = stack_setting ops w j)
    | InvalidSize | Unsupported => after = w
    end.

  Definition configured_size i w size status :=
    match status with Accepted => size | _ => stack_setting ops w i end.

  Lemma read_configuration t i w size status after :
    set_stack_step t i w size status after ->
    stack_setting ops after i = configured_size i w size status.
  Proof. destruct status; simpl; [by intros (_ & _ & _ & Hsize & _)|by intros (_ & _ & ->)..]. Qed.

  Lemma stack_is_local t i w size status after j :
    i <> j -> set_stack_step t i w size status after ->
    stack_setting ops after j = stack_setting ops w j.
  Proof.
    intros Hne (_ & _ & Hstep). destruct status; [exact (proj2 (proj2 Hstep) j Hne)|by subst after..].
  Qed.

  Lemma stack_default t i w status after :
    set_stack_step t i w 0 status after ->
    status = Accepted /\ stack_setting ops after i = 0%Z.
  Proof.
    intros Hstep. have Hstatus : status = Accepted := proj1 Hstep.
    by rewrite (read_configuration _ _ _ _ _ _ Hstep) Hstatus.
  Qed.

  Lemma stack_too_small t i w size status after :
    custom_stacks ops = true -> (0 < size < 32768)%Z ->
    set_stack_step t i w size status after -> status = InvalidSize /\ after = w.
  Proof.
    intros Henabled [Hpositive Hsmall] (Hresult & _ & Hstep).
    have Hnonzero : Z.eqb size 0 = false by apply Z.eqb_neq; lia.
    rewrite /pthread_stack Hnonzero Henabled (proj2 (Z.ltb_lt _ _) Hsmall) in Hresult.
    by subst status.
  Qed.
End Operations.

Definition info_description : StructSequence.description :=
  StructSequence.Description (ascii "sys.thread_info")
    (Some (ascii "sys.thread_info" ++ [10%Z; 10%Z] ++
      ascii "A named tuple holding information about the thread implementation."))
    [StructSequence.Member (Some (ascii "name")) (Some (ascii "name of the thread implementation"));
     StructSequence.Member (Some (ascii "lock")) (Some (ascii "name of the lock implementation"));
     StructSequence.Member (Some (ascii "version")) (Some (ascii "name and version of the thread library"))] 3.

Lemma info_fields : StructSequence.valid_description info_description /\
  StructSequence.match_args info_description = [ascii "name"; ascii "lock"; ascii "version"].
Proof. split; [split; [done|constructor]|done]. Qed.

Record info_model (W I O E : Type) := InfoModel {
  can_initialize_info : I -> W -> Prop;
  build_info_row : I -> effect W O E;
  rows : StructSequence.row_model W O E;
  row_type : W -> O -> O;
  field_value : W -> O -> option text -> Prop;
  library_name : text;
  lock_name : option text;
  library_version : option text
}.
Arguments InfoModel {W I O E} _ _ _ _ _ _ _ _.
Arguments can_initialize_info {W I O E} _.
Arguments build_info_row {W I O E} _.
Arguments rows {W I O E} _.
Arguments row_type {W I O E} _.
Arguments field_value {W I O E} _.
Arguments library_name {W I O E} _.
Arguments lock_name {W I O E} _.
Arguments library_version {W I O E} _.

(* The optional version can be Python None when the host cannot supply
   it or filesystem decoding fails. *)
Definition info_call {W I O E} (info : info_model W I O E) i : effect W O E :=
  fun w out after => build_info_row info i w out after /\
    match out with
    | Raised _ => True
    | Returned obj =>
        StructSequence.registered (rows info) after (row_type info after obj) info_description /\
        exists name lock version,
          StructSequence.public_items (rows info) after obj = Some [name; lock; version] /\
          field_value info after name (Some (library_name info)) /\
          field_value info after lock (lock_name info) /\
          (field_value info after version (library_version info) \/ field_value info after version None)
    end.

Lemma three_fields {W I O E} (info : info_model W I O E) i w obj after :
  info_call info i w (Returned obj) after ->
  exists items, StructSequence.public_items (rows info) after obj = Some items /\ length items = 3.
Proof.
  intros (_ & _ & name & lock & version & Hrow & _). by exists [name; lock; version].
Qed.
