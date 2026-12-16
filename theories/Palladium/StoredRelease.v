From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression Block StatementSlots WithTailRuns Statements StatementRaise
  StatementAssign CatchDecision NestedCatchRuns StoredLocals StoredBlock.

(* Local releases can change the public world. A runtime handles any
   internal cleanup failures before restoring the pending indicator.
   The release model may include an observable callback, including on
   paths where no later expression reads the local by name. *)
Definition release_action (W Id : Type) := list Id -> option Id -> W -> W -> Prop.

(* One independent pin suffices for any number of simultaneous aliases.
   This tests set inclusion, not multiplicity of the values being dropped. *)
Definition covered_by {Id} (pins dropped : list Id) :=
  ∀ x, x ∈ dropped -> x ∈ pins.
Definition silent_for {W Id} (pins : list Id) (release : release_action W Id) :=
  ∀ dropped e w, covered_by pins dropped -> ∀ u, release dropped e w u <-> u = w.

Definition local_drops {Id A E} (place : LocalStore.site) (out : local_result Id A E) :=
  match place with
  | LocalStore.Save None => (write_back None out.1).2
  | _ => []
  end.

Section Effects.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable stmt : Expr.statement Name.
  Variable omit : list Name.
  Local Notation read names rhs := (statement_expression (api s) table names (Expr.Return rhs)).
  Local Notation action names bs :=
    (suite_effect api model table missing policy s names (store_bindings omit names bs stmt)).
  Variable release : release_action W Id.

  (* Release the displaced value before the next RHS. Release the final
     value of each fresh slot on both normal and exceptional exits. *)
  Fixpoint releasing names (bs : bindings Name) : local_effect W Id Id Id :=
    match bs with
    | [] => end_action (statement_expression (api s) table names stmt)
    | (name,rhs)::rest =>
        let target := slot_for omit names name in
        let place := LocalStore.locate target names in
        λ xs w out t, ∃ r mid, read names rhs xs w r mid ∧
          match r with
          | Raised e => out = (xs,Raised e) ∧ t = mid
          | Returned v =>
              let update := LocalStore.update place v xs in
              ∃ u current z, release update.2 None mid u ∧
                releasing (LocalStore.after_names target names) rest update.1 u current z ∧
                release (local_drops place current) (local_pending current) z t ∧
                out = LocalStore.leave place current
          end
    end.

  Variable pins : list Id.
  Fixpoint stores_covered names (bs : bindings Name) xs w :=
    match bs with
    | [] => True
    | (name,rhs)::rest =>
        let target := slot_for omit names name in
        let place := LocalStore.locate target names in
        let tail := LocalStore.after_names target names in
        ∀ v mid, read names rhs xs w (Returned v) mid ->
          let update := LocalStore.update place v xs in
          covered_by pins update.2 ∧ stores_covered tail rest update.1 mid ∧
          (∀ current z, action tail rest update.1 mid current z ->
            covered_by pins (local_drops place current))
    end.

  Theorem release_agrees names bs xs w :
    silent_for pins release -> stores_covered names bs xs w -> ∀ out t,
    releasing names bs xs w out t <-> action names bs xs w out t.
  Proof.
    intros Hsilent. induction bs as [|[name rhs] rest IH] in names,xs,w |- *; first done.
    intros Hcover out t. split.
    - intros (r & mid & Hr & Hnext). exists r,mid. split; first done.
      destruct r as [v|e]; last done.
      destruct (Hcover v mid Hr) as (Hbefore & Htail & Hafter).
      destruct Hnext as (u & current & z & Hfirst & Hrest & Hlast & ->).
      apply (Hsilent _ _ _ Hbefore) in Hfirst as ->.
      apply (IH _ _ _ Htail) in Hrest.
      apply (Hsilent _ _ _ (Hafter _ _ Hrest)) in Hlast as ->.
      by exists current.
    - intros (r & mid & Hr & Hnext). exists r,mid. split; first done.
      destruct r as [v|e]; last done.
      destruct (Hcover v mid Hr) as (Hbefore & Htail & Hafter).
      destruct Hnext as (current & Hrest & ->).
      exists mid,current,t. split; first by apply Hsilent.
      split; first by apply (IH _ _ _ Htail).
      split; last done. by apply (Hsilent _ _ _ (Hafter _ _ Hrest)).
  Qed.
End Effects.
