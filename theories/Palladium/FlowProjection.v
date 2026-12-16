From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionCompiler ExpressionOwnership FrameProjection FrameLift SortServices SortProjection
  SortLift SegmentEffect Flow FlowTyping.

Section Projection.
  Context {W V Id : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable table : pools Id.
  Local Notation check inputs := (projects_code view valid steady high low table inputs).
  Local Notation stack_steps api inputs := (stack_eval api table inputs Possible).

  Lemma project_possible_stack policy inputs stack code v k fail k' fail' :
    valid v -> check inputs policy stack code v ->
    (∀ vs t, valid t -> k vs t -> k' vs (view t)) ->
    (∀ e t, valid t -> fail e t -> fail' e (view t)) ->
    stack_steps low inputs code stack v k fail ->
    stack_steps high inputs code stack (view v) k' fail'.
  Proof.
    induction code as [|op code IH] in stack,v |- *.
    - intros Hv _ Hk _ Hrun. by apply Hk.
    - intros Hv [Hsite Hnext] Hk Hfail (r & t & Hrun & Hresume).
      destruct (site_step _ _ _ _ _ _ _ _ _ _ _ _ _ Hsite Hv Hrun) as [Hpublic Hvalid].
      exists r,(view t). split; first done. destruct r as [y|e].
      + eapply IH; [done|by apply Hnext|done|done|done].
      + by apply Hfail.
  Qed.

  Lemma project_segment policy inputs code v out t :
    valid v -> check inputs policy [] code v ->
    segment_effect low table inputs code v out t ->
    segment_effect high table inputs code (view v) out (view t) ∧ valid t.
  Proof.
    intros Hv Hcode Hrun.
    have Hlow : stack_return low table inputs Possible code [] v (λ r u, r = out ∧ u = t).
    { apply segment_possible. by exists out,t. }
    have Hhigh : stack_return high table inputs Possible code [] (view v)
        (λ r u, r = out ∧ u = view t ∧ valid t).
    { unfold stack_return in Hlow |- *.
      eapply (project_possible_stack _ _ _ _ _ _ _ _ _ Hv Hcode); last exact Hlow.
      - intros [|x [|y ys]] u Hu; try done. by intros [-> <-].
      - intros e u Hu [-> <-]. done. }
    apply segment_possible in Hhigh as (r & u & H & -> & -> & Ht). done.
  Qed.

  Variable boolean : Id -> option bool.
  Variable policy : call_policy.
  Local Notation code_ok inputs := (check inputs policy []).

  (* Coverage follows the concrete runs. An unselected branch can
     use an operation that the target runtime does not implement. *)
  Fixpoint projects_routes path inputs v : Prop :=
    match path with
    | ExitRoute c => code_ok inputs c v
    | BindRoute c rest => code_ok inputs c v ∧
        ∀ x t, segment_effect low table inputs c v (Returned x) t ->
          projects_routes rest (x::inputs) t
    | TestRoute c yes no => code_ok inputs c v ∧
        ∀ x t, segment_effect low table inputs c v (Returned x) t ->
          match branch_bit boolean x with
          | Some true => projects_routes yes inputs t
          | Some false => projects_routes no inputs t
          | None => True
          end
    end.

  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation extension := (extended_policy view roots private).

  Theorem project_route_services path inputs v :
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    valid v -> projects_routes path inputs v ->
    route_services high boolean table γ heap roots policy path inputs (view v) ->
    route_services low boolean table γ graph extension policy path inputs v.
  Proof.
    intros Hp. induction path as [c|c rest IH|c yes IHy no IHn] in inputs,v |- *.
    - intros Hv Hcode Hservices. exact (project_services _ _ _ _ _ _ _ Hp _ _ _ _ _ _ _ _
        Hv Hcode Hservices).
    - intros Hv [Hcode Hafter] [Hsvc Hmore]. split.
      + exact (project_services _ _ _ _ _ _ _ Hp _ _ _ _ _ _ _ _ Hv Hcode Hsvc).
      + intros x t Hrun. destruct (project_segment _ _ _ _ _ _ Hv Hcode Hrun) as [Hstep Ht].
        exact (IH _ _ Ht (Hafter _ _ Hrun) (Hmore _ _ Hstep)).
    - intros Hv [Hcode Hafter] [Hsvc Hmore]. split.
      + exact (project_services _ _ _ _ _ _ _ Hp _ _ _ _ _ _ _ _ Hv Hcode Hsvc).
      + intros x t Hrun. destruct (project_segment _ _ _ _ _ _ Hv Hcode Hrun) as [Hstep Ht].
        specialize (Hafter _ _ Hrun). specialize (Hmore _ _ Hstep).
        unfold classified in Hmore |- *. destruct (branch_bit boolean x) as [[|]|].
        * exact (IHy _ _ Ht Hafter Hmore).
        * exact (IHn _ _ Ht Hafter Hmore).
        * done.
  Qed.
End Projection.

Lemma routes_covered {W V Id} (view : V -> W) valid steady
    (high : expression_runtime W Id) low table boolean path inputs v :
  frame_projection view valid steady high low ->
  projects_routes view valid steady high low table boolean SharedCalls path inputs v.
Proof.
  intros H. induction path as [c|c rest IH|c yes IHy no IHn] in inputs,v |- *.
  - by apply shared_covered.
  - split; first by apply shared_covered. intros. apply IH.
  - split; first by apply shared_covered. intros x t _.
    destruct (branch_bit boolean x) as [[|]|]; [apply IHy|apply IHn|done].
Qed.
