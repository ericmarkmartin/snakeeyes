From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP SequentialWP FrameProjection
  PublicBinding DescriptorContract UseResult DispatchFollow FollowGraph GetterHeap
  HookStackGraph HookStackProgram HookStackLookup HookStackContract HookFollow.

Section Client.
  Context {Σ : gFunctors}.
  Variable accept : bool.
  Variable runtime : hook_state -> option nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.
  Variable entry : binding Σ (nat * list nat) (api_result nat nat).
  Local Notation state := (registered_state runtime hold 22).

  Definition query_post c abort (out : option nat * api_result nat nat) : iProp Σ :=
    ⌜out = query_out c accept abort⌝ ∗ hold 2 ∗ hold (query_input c) ∗
    (match out.1 with Some y => hold y | None => emp end) ∗ success_refs hold out.2 ∗
    state (query_state c accept abort) (pending out.2).

  Lemma run_queries c abort :
    hook_query accept runtime hold entry 22 -∗
    hold 2 -∗ hold (query_input c) -∗ state (Installed abort,0) None -∗
    run (use_result (registered_pair 22 entry)) (2,query_input c) (query_post c abort).
  Proof.
    iIntros "#H Hx Hk Hw".
    iPoseProof (use_relational state hold hold (public_lookup accept) _ 2 (query_input c)
      (Installed abort,0) with "H Hx Hk Hw") as "Hrun".
    iApply (run_wand with "Hrun"). iIntros (out) "Hpost".
    iDestruct "Hpost" as (u Hact) "(Hx & Hk & Hy & Ho & Hu)".
    have H : use_action (query_invocation accept) 2 (query_input c) (Installed abort,0) out u.
    { clear - Hact. destruct out as [[y|] r].
      - destruct Hact as (mid & Hf & Hs). exists mid. split; by apply variable_lookup.
      - destruct r; first done. by apply variable_lookup. }
    apply query_exact in H as [Hout ->]. rewrite /query_post. by iFrame.
  Qed.
End Client.

Section Machine.
  Context {V Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state V nat)}.
  Variable p : procedures V nat nat Frame Native C K.
  Variable m : call_semantics V nat nat Frame Native.
  Variable δ : gname.
  Variable view : V -> hook_state.
  Variable valid : V -> Prop.
  Variable runtime : V -> option nat -> iProp Σ.
  Variable hold : nat -> iProp Σ.
  Variable accept : bool.
  Local Notation actual := (physical δ runtime).
  Local Notation visible := (public_state view valid actual).

  (* Discharge this client against a concrete linked machine while
     keeping its representation opaque across both invocations. *)
  Theorem wp_queries c abort :
    projects_calls view valid (hooked_calls accept) (call m) ->
    call_spec m actual hold (stack_call p δ) -∗
    hold 2 -∗ hold (query_input c) -∗
    registered_state visible hold 22 (Installed abort,0) None -∗
    sequential_wp (use_stack p 22 2) δ (use_start p 22 2 (query_input c))
      (query_post accept visible hold c abort).
  Proof.
    iIntros (Hproject) "#H Hx Hk Hw". iApply wp_use_result.
    iApply (run_queries accept visible hold _ c abort with "[] Hx Hk Hw").
    iApply (projected_query accept view valid actual hold m _ 22 (or_intror eq_refl) Hproject).
    by iApply dispatch_closed.
  Qed.
End Machine.
