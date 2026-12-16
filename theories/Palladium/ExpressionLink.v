From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Ownership Size ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionInterop
  ExpressionEntry ExpressionForward.

(* A table with stable selection by callable identity and arguments.
   The invocation itself can still depend on the current world. *)
Definition direct_choice {Σ Id K} (choose : Id -> list Id -> K) :
    binding Σ (Id * list Id) K.
Proof.
  refine {| run := λ a Φ, Φ (choose a.1 a.2) |}.
  iIntros (a Φ Ψ) "Hv Hpost". by iApply "Hpost".
Defined.

Section Link.
  Context {W Frame Native : Type} `{EqDecision Frame, Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable code : Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable key : Frame.
  Variable choose : Id -> list Id -> destination Frame Native.
  Variable δ : gname.
  Local Notation target := (PythonFrame (Native := Native) key).
  Local Notation forward := (frame_entry (Σ := Σ) api (forward_body code) δ).
  Local Notation atomic := (call_entry (Σ := Σ) m δ).

  (* The outer entry runs the compiled body. The remaining destinations
     are interpreted as individual abstract transitions. *)
  Definition forwarding_entries (k : destination Frame Native) :=
    match k with
    | PythonFrame body => if decide (body = key) then forward else atomic
    | _ => atomic
    end.
  Definition linked_forward := item_selection (direct_choice choose) forwarding_entries.

  Lemma linked_outer f xs Φ :
    choose f xs = target -> run linked_forward (f,xs) Φ = run forward (f,xs) Φ.
  Proof.
    intros Hsel. change (run (forwarding_entries (choose f xs)) (f,xs) Φ = run forward (f,xs) Φ).
    by rewrite Hsel /forwarding_entries decide_True.
  Qed.

  Lemma linked_other k :
    k ≠ target -> forwarding_entries k = atomic.
  Proof. intros Hk. destruct k as [other|n|]; try done. rewrite /forwarding_entries decide_False; congruence. Qed.

  Hypothesis resolves : ∀ f xs w, resolve m f xs w = choose f xs.
  Hypothesis forwards : unary_entry m target (relay m).

  (* The nested call has arity zero. By the selected entry's unary
     contract, it cannot select the current frame implementation. *)
  Lemma linked_inner f x w :
    resolve m f [x] w = target ->
    ∀ Φ, run linked_forward (x,[]) Φ -∗ run atomic (x,[]) Φ.
  Proof.
    intros _ Φ. change (run (forwarding_entries (choose x [])) (x,[]) Φ -∗ run atomic (x,[]) Φ).
    rewrite linked_other; first by iIntros "$".
    rewrite -(resolves x [] w). intros Hsel.
    by destruct (forwards _ _ _ Hsel) as (y & Hbad & _).
  Qed.

  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation hold := (root γ).
  Local Notation state := (physical δ (graph_runtime heap γ id extra)).
  Hypothesis linked : call_object api = call m.
  Hypothesis available : ∀ f x w, resolve m f [x] w = target -> live (heap w) code.

  Local Lemma target_decision k : Decision (k = target).
  Proof.
    destruct k as [body|n|]; try by right.
    destruct (decide (body = key)); [left|right]; congruence.
  Qed.

  Theorem link_forward :
    (□ ∀ k, ⌜k ≠ target⌝ -∗ body_spec m state hold k atomic) -∗
    call_spec m state hold linked_forward.
  Proof.
    iIntros "#Hothers". iApply (link_recursive with "[]").
    - iIntros "!>" (f xs w) "Hf Hxs Hw". rewrite /direct_choice /=.
      iFrame. iPureIntro. symmetry. apply resolves.
    - iIntros "!>" (k) "Hcalls".
      destruct (target_decision k) as [->|Hk].
      + rewrite /forwarding_entries decide_True; last done.
        iApply (guarded_forward_linked api code γ heap extra m key linked forwards available δ
          linked_forward with "Hcalls").
        exact linked_inner.
      + rewrite linked_other; last done. by iApply "Hothers".
  Qed.
End Link.
