From iris.base_logic.lib Require Import ghost_var mono_nat.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackGraph StackProgram
  SavedGlobalModel SavedGlobalGraph LateLookup LateDispatch LateTyping
  PrivateCallbacks PrivateTrace PrivateFallback PrivateSafety.

(* Count rejected calls, independently of the public global-read count.
   A client can keep a lower bound across a call of arbitrary depth.
   The binding consumes full authority at each failed invocation. *)
Definition count_rejection (_ : nat) (_ : list nat) := S.
Definition counted_program allowed mutable :=
  logging_program count_rejection (reject_call 7)
    (late_select mutable) (logged_api allowed) logged_bodies.
Definition counted_calls allowed mutable := stack_semantics (counted_program allowed mutable).

Section Counter.
  Context `{!mono_natG Σ}.
  Definition counting ξ n : iProp Σ := mono_nat_auth_own ξ 1 n.

  Lemma initial_count n :
    ⊢ |==> ∃ ξ, counting ξ n ∗ (∀ k, counting ξ k -∗ ⌜n ≤ k⌝).
  Proof.
    iMod (mono_nat_own_alloc n) as (ξ) "[Hcount #Hlb]".
    iModIntro. iExists ξ. iFrame. iIntros (k) "Hk".
    by iDestruct (mono_nat_lb_own_valid with "Hk Hlb") as %[_ Hle].
  Qed.

  Lemma raised_count ξ f xs n :
    counting ξ n ==∗ counting ξ (count_rejection f xs n).
  Proof.
    iIntros "Hcount". iMod (mono_nat_own_update (S n) (Nat.le_succ_diag_r n) with "Hcount") as "[H _]".
    by iFrame.
  Qed.
End Counter.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state (lookup_world*nat) nat); mono_natΣ].

(* The public conclusion uses the unoptimized dispatcher. The lower
   bound is obtained from the private resource returned by the linked
   stack, after all intervening calls and any exception transfer. *)
Theorem counted_safe allowed mutable w k :
  adequate (Λ:=stack_language (counted_program allowed mutable)) NotStuck
    (Dispatching 10 logged_args []) ((w,k),None)
    (λ out σ, σ.2 = pending out ∧
      call (counted_calls allowed mutable) 10 logged_args (w,k) out σ.1 ∧
      stack_graph_exit (logged_calls allowed mutable) lookup_heap 10 logged_args w out σ.1.1 ∧
      k ≤ σ.1.2).
Proof.
  apply (private_stack_safe (counted_program allowed mutable) (logged_calls allowed mutable)
    lookup_heap resources lookup_extra counting Nat.le _ _ _ _ []).
  - intros f xs [u i] r [v j] Hcall _. split; last done.
    apply late_equivalent.
    apply (logging_calls count_rejection (reject_call 7) (late_select mutable)
      (logged_api allowed) logged_bodies f xs u i). by exists j.
  - apply binding_closed.
  - constructor; first by exists (global_plain [9;11]).
    constructor; first by exists (global_plain [4;11]).
    constructor; [by exists global_receiver|constructor].
  - by iIntros (γ) "H _ _"; iFrame.
  - apply initial_count.
  - intros Hinv γ ξ δ.
    iApply (logging_link count_rejection (late_select mutable) (logged_api allowed)
      logged_bodies 7 γ lookup_heap (lookup_extra γ) (counting ξ) δ).
    + intros u. by exists (global_plain []).
    + by iIntros (u) "$".
    + apply raised_count.
    + apply late_native.
    + apply late_ready.
Qed.
