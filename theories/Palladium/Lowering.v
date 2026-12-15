From Stdlib Require Import Bool PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Language Scope Named.

(* The compiler uses names alone. A missing binding rejects the
   entire instruction tree, including unreachable alternatives. *)
Section Compile.
  Context `{EqDecision Name} {F : Type}.

  Fixpoint resolve (x : Name) (names : list Name) : option nat :=
    match names with
    | [] => None
    | y :: rest => match decide (x = y) with left _ => Some 0 | right _ => S <$> resolve x rest end
    end.

  Fixpoint lower (xs zs : list Name) (body : named Name F) : option (code F) :=
    match body with
    | NCopy y x next =>
        match resolve x xs, lower (y::xs) zs next with
        | Some i, Some k => Some (Copy i k)
        | _, _ => None
        end
    | NCall f x next =>
        match resolve x xs, lower xs zs next with
        | Some i, Some k => Some (Call f i k)
        | _, _ => None
        end
    | NReturnLength x =>
        match resolve x xs with Some i => Some (ReturnLength i) | None => None end
    | NReturnConstant z => Some (ReturnConstant z)
    | NBindLength y x next =>
        match resolve x xs, lower xs (y::zs) next with
        | Some i, Some k => Some (BindLength i k)
        | _, _ => None
        end
    | NIfZero x yes no =>
        match resolve x zs, lower xs zs yes, lower xs zs no with
        | Some i, Some left_branch, Some right_branch => Some (IfZero i left_branch right_branch)
        | _, _, _ => None
        end
    | NReturnScalar x =>
        match resolve x zs with Some i => Some (ReturnScalar i) | None => None end
    | NBindItem y x n next =>
        match resolve x xs, lower (y::xs) zs next with
        | Some i, Some k => Some (BindItem i n k)
        | _, _ => None
        end
    | NTryCall f x yes y no =>
        match resolve x xs, lower xs zs yes, lower (y::xs) zs no with
        | Some i, Some on_success, Some on_error => Some (TryCall f i on_success on_error)
        | _, _, _ => None
        end
    | NRaiseLocal x =>
        match resolve x xs with Some i => Some (RaiseLocal i) | None => None end
    end.

  Definition lower_process {Id} (p : named_process Name Id F) : option (process Id F) :=
    match p with
    | NamedFrame xs zs body =>
        match lower xs.*1 zs.*1 body with
        | Some c => Some (InFrame xs.*2 zs.*2 c)
        | None => None
        end
    | NamedFinished out => Some (Finished out)
    | NamedCatching xs zs e y no =>
        match lower (y::xs.*1) zs.*1 no with
        | Some c => Some (Catching xs.*2 zs.*2 e c)
        | None => None
        end
    end.

  Lemma resolve_bound x xs i : resolve x xs = Some i -> i < length xs.
  Proof.
    induction xs as [|y xs IH] in i |- *; simpl; first discriminate.
    destruct (decide (x = y)); first by intros [= <-]; apply Nat.lt_0_succ.
    destruct (resolve x xs) as [j|] eqn:Hj; last discriminate.
    intros [= <-]. apply (proj1 (Nat.succ_lt_mono _ _)). by apply IH.
  Qed.

  (* Both procedures pick the nearest binding, even with shadowing. *)
  Lemma resolve_fetch {A} x (env : list (Name * A)) i :
    resolve x env.*1 = Some i -> fetch x env = env.*2 !! i.
  Proof.
    induction env as [|[y v] env IH] in i |- *; simpl; first discriminate.
    destruct (decide (x = y)); first by intros [= <-].
    intros (j & Hj & ->)%fmap_Some. exact (IH j Hj).
  Qed.
End Compile.

(* Expose the resolve/lower equations of each operand and subterm. *)
Ltac palladium_invert_lower H :=
  cbn [lower_process lower] in H;
  repeat match type of H with
  | context [resolve ?x ?xs] =>
      let i := fresh "idx" in let Hi := fresh "Hidx" in
      destruct (resolve x xs) as [i|] eqn:Hi; [|discriminate]
  | context [lower ?xs ?zs ?sub] =>
      let c := fresh "code" in let Hc := fresh "Hcode" in
      destruct (lower xs zs sub) as [c|] eqn:Hc; [|discriminate]
  end;
  injection H as <-.

Section Scope.
  Context `{EqDecision Name} {F : Type}.

  Theorem lower_scoped (body : named Name F) xs zs target :
    lower xs zs body = Some target -> check_scope (length xs) (length zs) target = true.
  Proof.
    induction body in xs,zs,target |- *; intros Hcode; palladium_invert_lower Hcode;
      simpl; rewrite ?andb_true_iff ?Nat.ltb_lt; repeat split.
    all: match goal with
    | H : resolve _ _ = Some _ |- _ => exact (resolve_bound _ _ _ H)
    | IH : ∀ _ _ _, lower _ _ ?sub = Some _ -> _, H : lower _ _ ?sub = Some _ |- _ =>
        exact (IH _ _ _ H)
    end.
  Qed.

  Corollary lower_process_scoped {Id} (p : named_process Name Id F) target :
    lower_process p = Some target -> scoped target.
  Proof.
    destruct p as [xs zs body|out|xs zs e y no]; cbn [lower_process].
    - destruct (lower xs.*1 zs.*1 body) as [c|] eqn:Hc; last discriminate.
      intros [= <-]. apply lower_scoped in Hc. rewrite !length_fmap in Hc. by rewrite /scoped !length_fmap.
    - by intros [= <-].
    - destruct (lower (y::xs.*1) zs.*1 no) as [c|] eqn:Hc; last discriminate.
      intros [= <-]. apply lower_scoped in Hc. cbn [length] in Hc.
      rewrite !length_fmap in Hc. by rewrite /scoped !length_fmap.
  Qed.
End Scope.
