From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Result Effects Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine ExpressionOwnership
  OperandSort SortServices SortProgress SortTyping SegmentEffect BlockCheck BlockTyping
  Flow FlowCompiler FlowCheck.

Definition classified {Id} (boolean : Id -> option bool) (v : datum Id) (yes no : Prop) :=
  match branch_bit boolean v with Some true => yes | Some false => no | None => False end.

Section Typing.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable policy : call_policy.
  Local Notation scope inputs := (runtime_layout table inputs).
  Local Notation needs inputs := (services api table inputs γ heap roots policy []).
  Local Notation typed inputs := (typing_for api table inputs γ heap roots policy).
  Local Notation action := (segment_effect api table).

  (* Static sorts are needed on both paths. Dynamic evidence is needed
     only for the selected arm in the actual post-test world. If a
     test raises, the caller never needs a service for either arm. *)
  Fixpoint route_services program inputs w : Prop :=
    match program with
    | ExitRoute c => needs inputs c w
    | BindRoute c rest => needs inputs c w ∧
        ∀ v t, action inputs c w (Returned v) t -> route_services rest (v :: inputs) t
    | TestRoute c yes no => needs inputs c w ∧
        ∀ v t, action inputs c w (Returned v) t ->
          classified boolean v (route_services yes inputs t) (route_services no inputs t)
    end.

  Variable post : expression_result Id -> W -> Prop.

  Fixpoint routes_typed program inputs w : Prop :=
    match program with
    | ExitRoute c => typed inputs post [] c w
    | BindRoute c rest =>
        typed inputs (λ r t,
          match r with
          | Returned v => routes_typed rest (v :: inputs) t
          | Raised e => post (Raised e) t
          end) [] c w
    | TestRoute c yes no =>
        typed inputs (λ r t,
          match r with
          | Returned v => classified boolean v (routes_typed yes inputs t) (routes_typed no inputs t)
          | Raised e => post (Raised e) t
          end) [] c w
    end.

  Theorem check_routes_typed program inputs w s :
    check_routes (scope inputs) program = Some s ->
    route_services program inputs w ->
    (∀ r t, result_has_sort s r ->
      run_routes api boolean table Possible program inputs w (λ z u, z = r ∧ u = t) -> post r t) ->
    routes_typed program inputs w.
  Proof.
    induction program as [c|c rest IH|c yes IHy no IHn] in inputs,w |- *.
    - intros Hs Hneed Hpost. eapply segment_typed; [exact Hs|exact Hneed|].
      intros r t Hr Hrun. apply Hpost; first done.
      apply segment_possible. by exists r,t.
    - intros (k & Hk & Hcheck)%bind_Some [Hneed Hmore] Hpost.
      eapply segment_typed; [exact Hk|exact Hneed|].
      intros [v|e] t Hr Hrun.
      + change (sort_of v = k) in Hr. subst k.
        apply (IH (v :: inputs) t Hcheck (Hmore _ _ Hrun)).
        intros out u Hout Hu. apply Hpost; first done.
        apply segment_possible. by exists (Returned v),t.
      + apply Hpost; first done. apply segment_possible. by exists (Raised e),t.
    - intros ([k Hk] & Hy & Hn)%check_both [Hneed Hmore] Hpost.
      eapply segment_typed; [exact Hk|exact Hneed|].
      intros [v|e] t Hr Hrun.
      + specialize (Hmore _ _ Hrun). unfold classified in Hmore |- *.
        destruct (branch_bit boolean v) as [[|]|] eqn:Hbit; last done.
        * apply (IHy inputs t Hy Hmore). intros out u Hout Hu. apply Hpost; first done.
          apply segment_possible. exists (Returned v),t. split; first done. by rewrite Hbit.
        * apply (IHn inputs t Hn Hmore). intros out u Hout Hu. apply Hpost; first done.
          apply segment_possible. exists (Returned v),t. split; first done. by rewrite Hbit.
      + apply Hpost; first done. apply segment_possible. by exists (Raised e),t.
  Qed.
End Typing.
