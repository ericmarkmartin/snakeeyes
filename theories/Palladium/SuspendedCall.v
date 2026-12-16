From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing Collection Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership RootList Size Reference
  Tracing Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding Expression ExpressionOwnership
  ExpressionBoundary ExpressionInterop FrameControl SuspendedRoots.

(* Source order is recovered only for the callable and the current
   argument vector. Earlier operands stay in the suspended frame,
   including any additional occurrences of those same identities. *)
Definition request_roots {Id} (saved : frame_save Id) f args :=
  active_roots (saved_pool saved) (saved_inputs saved)
    (request_operands f args (saved_stack saved)).

Section Loans.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Local Notation refs := (list_roots γ).
  Variable saved : frame_save Id.
  Local Notation protected := (suspended_roots saved).

  Lemma split_request f xs :
    refs (request_roots saved f xs) ⊣⊢ root γ f ∗ refs xs ∗ refs protected.
  Proof.
    rewrite /request_roots /request_operands /suspended_roots /active_roots
      stack_roots_app ordered_roots -app_assoc list_roots_app reverse_loans list_roots_cons.
    by rewrite assoc.
  Qed.

  Theorem suspended_survive h roots :
    object_store γ h roots -∗ refs protected -∗
      ⌜list_to_set_disj protected ⊆ roots ∧ Forall (live (sweep h roots)) protected⌝.
  Proof.
    iIntros "Hs Hsaved".
    iDestruct (list_roots_included with "Hs Hsaved") as %Hcovered.
    iDestruct (trace_valid with "Hs") as %[Hheap Hroots].
    iPureIntro. split; first done. apply Forall_forall. intros x Hx.
    apply (proj2 (sweep_live _ _ x Hheap Hroots)), ReachRoot.
    rewrite -elem_of_list_to_set_disj in Hx. by multiset_solver.
  Qed.

  Context {W Frame Native : Type} `{!ghost_varG Σ (machine_state W Id)}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable entry : binding Σ (Id * list Id) (api_result Id Id).
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).

  (* The post exposes the ledger after the call's updates.
     The pending exception, if any,
     accounts for its own occurrence alongside the saved operands. *)
  Definition saved_after f xs w out :=
    (∃ t roots,
      ⌜call m f xs w out t ∧ list_to_set_disj protected ⊆ roots ∧
        Forall (live (sweep (heap t) roots)) protected⌝ ∗
      token (t,pending out) ∗ object_store γ (heap t) roots ∗
      indicator_root γ id (pending out) ∗ extra t (pending out) ∗
      root γ f ∗ refs xs ∗ success_refs (root γ) out ∗ refs protected)%I.

  Theorem invoke_suspended f xs w :
    call_spec m (physical δ core) (root γ) entry -∗
    token (w,None) -∗
    protected_frame γ heap (private_roots extra) (request_roots saved f xs) w None -∗
    run entry (f,xs) (saved_after f xs w).
  Proof.
    iIntros "#Hcall Ht H".
    iEval (rewrite expose_ledger split_request) in "H".
    iDestruct "H" as "[Hcore (Hf & Hargs & Hsaved)]".
    iApply (run_wand with "(Hcall Hf Hargs [$Ht $Hcore])").
    iIntros (out) "H". iDestruct "H" as (t Hstep) "((Hf & Hargs & Hr) & Ht & Hgraph & Hextra)".
    iDestruct "Hgraph" as (roots) "[Hs Herr]".
    iDestruct (suspended_survive with "Hs Hsaved") as %Hlive.
    iExists t,roots. iFrame. by iPureIntro.
  Qed.

  Lemma resume_suspended f xs w out :
    saved_after f xs w out -∗
    ∃ t, ⌜call m f xs w out t⌝ ∗ physical δ core t (pending out) ∗
      refs (request_roots saved f xs) ∗ success_refs (root γ) out.
  Proof.
    iIntros "H". iDestruct "H" as (t roots [Ha _])
      "(Ht & Hs & He & Hextra & Hf & Hargs & Hr & Hsaved)".
    iExists t. rewrite split_request /physical /graph_runtime /graph_state.
    by iFrame.
  Qed.
End Loans.
