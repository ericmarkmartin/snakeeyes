From Stdlib Require Import Bool PeanoNat.
From iris.program_logic Require Import language adequacy.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Palladium Require Import Language Bounds.

(* A syntax-only pass checks both branches. Amounts count object
   locals and scalar registers independently. *)
Fixpoint check_scope {F} (locals registers : nat) (body : code F) : bool :=
  match body with
  | Copy i k | BindItem i _ k => Nat.ltb i locals && check_scope (S locals) registers k
  | BindLength i k => Nat.ltb i locals && check_scope locals (S registers) k
  | Call _ i k => Nat.ltb i locals && check_scope locals registers k
  | TryCall _ i yes no => Nat.ltb i locals && check_scope locals registers yes &&
      check_scope (S locals) registers no
  | IfZero i yes no => Nat.ltb i registers && check_scope locals registers yes &&
      check_scope locals registers no
  | ReturnLength i | RaiseLocal i => Nat.ltb i locals
  | ReturnScalar i => Nat.ltb i registers
  | ReturnConstant _ => true
  end.

Definition scoped {Id F} (p : process Id F) :=
  match p with
  | Finished _ => True
  | InFrame xs zs body => check_scope (length xs) (length zs) body = true
  | Catching xs zs _ no => check_scope (S (length xs)) (length zs) no = true
  end.

Definition operands_present {Id F} (p : process Id F) :=
  match p with
  | InFrame xs zs body =>
      match body with
      | Copy i _ | BindItem i _ _ | BindLength i _ | Call _ i _
      | TryCall _ i _ _ | ReturnLength i | RaiseLocal i => is_Some (xs !! i)
      | IfZero i _ _ | ReturnScalar i => is_Some (zs !! i)
      | ReturnConstant _ => True
      end
  | _ => True
  end.

Lemma scoped_operands {Id F} (p : process Id F) :
  scoped p -> operands_present p.
Proof.
  destruct p as [xs zs body|out|xs zs e no]; try done.
  destruct body; simpl; rewrite ?andb_true_iff ?Nat.ltb_lt ?lookup_lt_is_Some; tauto.
Qed.

Section Safety.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Local Notation L := (palladium m).

  Lemma scope_step p σ q τ :
    transition m p σ q τ -> scoped p -> scoped q.
  Proof.
    intros Hstep. destruct Hstep; simpl; rewrite ?andb_true_iff; try tauto.
    - destruct r; simpl; tauto.
    - destruct r; simpl; tauto.
    - unfold branch. destruct (decide _); simpl; tauto.
    - destruct r; simpl; tauto.
    - destruct r; simpl; tauto.
  Qed.

  (* The remaining dynamic obligations are stated conditionally on
     finding the operand. Thus a bad index is accounted for solely
     by operands_present. *)
  Definition runtime_ready (p : process Id F) (σ : machine_state W Id) :=
    match p with
    | Finished _ => True
    | Catching _ _ e _ => σ.2 = Some e
    | InFrame xs _ body =>
        σ.2 = None ∧
        match body with
        | Call f i _ | TryCall f i _ _ =>
            ∀ x, xs !! i = Some x -> ∃ r w, invoke_callback m f x σ.1 r w
        | ReturnLength i | BindLength i _ =>
            ∀ x, xs !! i = Some x -> ∃ r w, size_action m x σ.1 r w
        | BindItem i n _ =>
            ∀ x, xs !! i = Some x -> ∃ r w, read_payload m n x σ.1 r w
        | RaiseLocal i =>
            ∀ x, xs !! i = Some x -> exception_instance m σ.1 x
        | _ => True
        end
    end.

  Lemma transition_inputs p σ q τ :
    transition m p σ q τ -> operands_present p ∧ runtime_ready p σ.
  Proof.
    intros Hstep. destruct Hstep; simpl; repeat split; try done;
      first [by eexists; eassumption |
        intros y Hy; rewrite H in Hy; injection Hy as <-; eauto].
  Qed.

  Theorem not_stuck_iff p σ :
    not_stuck (Λ := L) p σ <-> operands_present p ∧ runtime_ready p σ.
  Proof.
    split.
    - intros [[v Hv]|Hred].
      + destruct p; [discriminate|done|discriminate].
      + apply reducible_iff in Hred as (q & τ & Hstep). by eapply transition_inputs.
    - intros [Hin Hready]. destruct σ as [w err], p as [xs zs body|out|xs zs e no].
      + right. apply reducible_iff. simpl in Hready. destruct Hready as [-> Hready].
        destruct body; simpl in Hin,Hready.
        all: try match type of Hin with is_Some _ => destruct Hin as [x Hx] end.
        all: try destruct (Hready x Hx) as (r & after & Hcall).
        all: do 2 eexists; econstructor; eauto.
      + left. by exists out.
      + right. apply reducible_iff. simpl in Hready. subst err.
        do 2 eexists. apply CaptureStep.
  Qed.

  Theorem scope_reachable p σ :
    scoped p ->
    ∀ ρ, rtc (erased_step (Λ := L)) ([p],σ) ρ ->
    ∃ q τ, ρ = ([q],τ) ∧ scoped q.
  Proof.
    intros Hok. apply rtc_ind_r.
    - by exists p, σ.
    - intros middle final _ [κ Hstep] (q & τ & -> & Hq).
      apply one_instruction in Hstep as (r & υ & -> & _ & Hnext).
      exists r, υ. split; first done. by eapply scope_step.
  Qed.

  Corollary scope_sound p σ q τ :
    scoped p -> rtc (erased_step (Λ := L)) ([p],σ) ([q],τ) ->
    operands_present q ∧ (not_stuck (Λ := L) q τ <-> runtime_ready q τ).
  Proof.
    intros Hok Hrun. destruct (scope_reachable _ _ Hok _ Hrun) as (r & υ & [= -> ->] & Hr).
    have Hin := scoped_operands _ Hr. rewrite not_stuck_iff. tauto.
  Qed.

  (* With the structural check discharged, operational safety reduces
     exactly to the dynamic obligations at the reachable instructions.
     The postcondition here places no constraints on returned values. *)
  Theorem checked_safety p σ :
    scoped p ->
    (adequate (Λ := L) NotStuck p σ (λ _ _, True) <->
      ∀ q τ, rtc (erased_step (Λ := L)) ([p],σ) ([q],τ) -> runtime_ready q τ).
  Proof.
    intros Hok. split.
    - intros Hsafe q τ Hrun. apply (proj1 (proj2 (scope_sound _ _ _ _ Hok Hrun))).
      exact (adequate_not_stuck _ _ _ _ Hsafe _ _ q eq_refl Hrun (ltac:(by left))).
    - intros Hready. constructor; first done.
      intros threads τ q _ Hrun Hq.
      destruct (scope_reachable _ _ Hok _ Hrun) as (r & υ & [= -> ->] & Hr).
      apply list_elem_of_singleton in Hq as ->.
      apply not_stuck_iff. split; [by apply scoped_operands|by apply Hready].
  Qed.
End Safety.
