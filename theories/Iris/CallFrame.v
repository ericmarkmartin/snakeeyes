From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods CallFrame.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods MethodComparison
  MethodInvocation OperatorPhase ItemCalls CapturedMethod.

Definition callable_refs {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) (t : method_target Id) :=
  (hold (method_function t) ∗ accepted_ref hold (leading_argument t))%I.

Definition packed_refs {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) (a : packed_args Id) :=
  (accepted_ref hold a.1 ∗ accepted_ref hold a.2)%I.

Lemma callable_roots `{Countable Id, !objectsG Σ Id} γ (t : method_target Id) :
  callable_refs (root γ) t ⊣⊢ target_refs γ t.
Proof. destruct t as [f [x|]]; done. Qed.

(* Keep the entire frame across descriptor preparation, invocation and
   target cleanup. None of these steps needs an ABI for argument passing. *)
Section Method.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E A : Type}.
  Variable methods : method_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable target : method_target Id -> iProp Σ.
  Variable frame : A -> iProp Σ.
  Variable invoke : method_target Id -> A -> effect W Id E.
  Variable key : list Z.
  Variable missing : Id -> effect W Id E.
  Local Notation args := (Id * A)%type.
  Local Notation result := (api_result Id E).
  Local Notation prepared := (api_result (method_target Id) E).
  Local Notation recv := (logical_receiver hold).
  Local Notation refs := (success_refs hold).
  Variable read : binding Σ Id (option Id).
  Variable prepare : Id -> binding Σ Id prepared.
  Variable call : binding Σ (method_target Id * A) result.
  Variable drop : binding Σ (method_target Id) unit.
  Variable absent : binding Σ Id result.

  Definition framed_binding : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run read a.1 (λ selected, match selected with
    | Some d => run (method_binding (prepare d) (reindex_binding call (λ t, (t,a.2))) drop) a.1 Φ
    | None => run absent a.1 Φ end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([d|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_framed_method :
    special_read_spec methods runtime hold key read -∗
    (□ ∀ d, prepare_spec methods runtime recv target key d (prepare d)) -∗
    item_call_spec runtime target frame hold invoke call -∗
    target_drop_spec methods runtime target drop -∗
    absent_method_spec methods runtime hold key missing absent -∗
    item_call_spec runtime hold frame hold (framed_method methods invoke key missing) framed_binding.
  Proof.
    iIntros "#Hread #Hprepare #Hcall #Hdrop #Hmissing !>" (x a w) "Hx Ha Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (selected) "(%Hlookup & Hx & Hw)".
    rewrite /run_effect /framed_method -Hlookup. destruct selected as [d|]; last first.
    { iApply (run_effect_wand with "(Hmissing [] Hx Hw)"); first by iPureIntro; symmetry.
      iIntros (out after _) "[Hx Hv]". by iFrame. }
    iPoseProof ("Hprepare" $! d x x w with "[] [Hx] Hw") as "H".
    { by iPureIntro; symmetry. } { by iFrame. }
    iPoseProof (run_effect_frame with "Ha H") as "H".
    iApply (run_chain runtime (prepare d)
      (cleanup_binding (reindex_binding call (λ t, (t,a))) drop) x
      (prepare_target methods d x) (call_prepared methods invoke a) w
      (λ out _, frame a ∗ recv x x ∗ success_refs target out)%I with "H []").
    - iIntros (e mid _) "(Ha & [_ Hx] & _)". by iFrame.
    - iIntros (t mid _) "(Ha & [_ Hx] & Ht) Hw".
      iApply (run_effect_frame with "Hx").
      iApply (release_captured runtime target (drop_target methods)
        (reindex_binding call (λ t, (t,a))) drop t (invoke t a) mid
        (λ out, frame a ∗ refs out)%I with "Hdrop (Hcall Ht Ha Hw)").
  Qed.
End Method.

Section Positional.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable target : method_target Id -> iProp Σ.
  Local Notation actuals xs := ([∗ list] a ∈ xs, hold a)%I.

  Lemma positional_spec key missing entry :
    item_call_spec runtime hold (λ xs, actuals xs) hold
      (framed_method methods (positional_frame methods) key missing) entry ⊣⊢
    invocation_spec runtime hold (MethodArithmetic.invoke_or methods key missing) entry.
  Proof. done. Qed.

  Lemma positional_targets call :
    (□ ∀ xs, target_call_spec methods runtime hold target xs (call xs)) -∗
    item_call_spec runtime target (λ xs, actuals xs) hold (positional_frame methods)
      (dependent_binding (λ p, reindex_binding (call p.2) fst)).
  Proof. iIntros "#H !>" (t xs w) "Ht Hxs Hw". by iApply ("H" $! xs t w with "Ht Hxs Hw"). Qed.
End Positional.
