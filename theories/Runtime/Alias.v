From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Effects OnError ObjectInit.
Import ListNotations.

Record alias_state (O : Type) := AliasState {
  origin : O;
  arguments : O;
  parameters : option O;
  vectorcall : bool
}.
Arguments AliasState {O} _ _ _ _.
Arguments origin {O} _.
Arguments arguments {O} _.
Arguments parameters {O} _.
Arguments vectorcall {O} _.

Record alias_model (W O E : Type) := {
  allocator : init_model W O E;
  alias_type : O;
  alias_layout : instance_layout;
  tuple_items : W -> O -> option (list O);
  pack : O -> effect W O E;
  callable_vector : W -> O -> bool;
  install_alias : O -> alias_state O -> W -> W -> Prop;
  alias_at : W -> O -> option (alias_state O);
  drop_incomplete : O -> option E -> W -> W -> Prop
}.
Arguments allocator {W O E} _.
Arguments alias_type {W O E} _.
Arguments alias_layout {W O E} _.
Arguments tuple_items {W O E} _.
Arguments pack {W O E} _.
Arguments callable_vector {W O E} _.
Arguments install_alias {W O E} _.
Arguments alias_at {W O E} _.
Arguments drop_incomplete {W O E} _.

Section Constructor.
  Context {W O E : Type}.
  Variable m : alias_model W O E.

  (* The PyTuple_Check is performed after allocating the alias. It
     accepts subclasses and reuses the original tuple object. *)
  Definition prepare_args arg : effect W O E :=
    fun w out after =>
      match tuple_items m w arg with
      | Some _ => succeed arg w out after
      | None => pack m arg w out after /\
          match out with
          | Returned tup => tuple_items m after tup = Some [arg]
          | Raised _ => True
          end
      end.

  Definition finish x src args : effect W O E :=
    fun w out after =>
      let state := AliasState src args None (callable_vector m w src) in
      out = Returned x /\ install_alias m x state w after /\ alias_at m after x = Some state.

  Definition allocate := generic_alloc (allocator m) (alias_type m) (alias_layout m) 0.

  Definition create_alias src arg :=
    chain allocate (fun x =>
      on_error (drop_incomplete m) x (chain (prepare_args arg) (finish x src))).

  Lemma alias_success src arg w x after :
    create_alias src arg w (Returned x) after ->
    exists first args mid, allocate w (Returned x) first /\
      prepare_args arg first (Returned args) mid /\
      alias_at m after x = Some (AliasState src args None (callable_vector m mid src)).
  Proof.
    unfold create_alias. rewrite chain_returned.
    intros (obj & first & Halloc & Hdone). rewrite keep_success, chain_returned in Hdone.
    destruct Hdone as (args & mid & Hargs & Heq & _ & Hstate).
    injection Heq as ->. exists first, args, mid. auto.
  Qed.

  Lemma reuse_tuple src arg w x after :
    (forall first, allocate w (Returned x) first -> exists items, tuple_items m first arg = Some items) ->
    create_alias src arg w (Returned x) after ->
    exists state, alias_at m after x = Some state /\ origin state = src /\
      arguments state = arg /\ parameters state = None.
  Proof.
    intros Htuple Hcall.
    destruct (alias_success _ _ _ _ _ Hcall) as (first & args & mid & Halloc & Hargs & Hstate).
    destruct (Htuple first Halloc) as [items Hitems].
    unfold prepare_args in Hargs. rewrite Hitems in Hargs.
    destruct Hargs as [Heq _]. injection Heq as ->. eexists. split; [eassumption|auto].
  Qed.

  Lemma pack_failure src arg w e after :
    create_alias src arg w (Raised e) after ->
    allocate w (Raised e) after \/
      exists x first failed, allocate w (Returned x) first /\
        tuple_items m first arg = None /\ pack m arg first (Raised e) failed /\
        drop_incomplete m x (Some e) failed after.
  Proof.
    unfold create_alias. rewrite chain_raised. intros [H|[x [first [Halloc Hcall]]]]; [auto|].
    right. destruct Hcall as [failed [Hfail Hdrop]]. apply chain_raised in Hfail.
    destruct Hfail as [Hfail|(tup & mid & _ & Hbad & _)]; [|discriminate].
    unfold prepare_args in Hfail. destruct (tuple_items m first arg) eqn:Htuple.
    - destruct Hfail as [Hbad _]. discriminate.
    - exists x, first, failed. tauto.
  Qed.
End Constructor.
