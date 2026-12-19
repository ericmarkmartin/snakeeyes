From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RetryCapture.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan OperatorPhase Realization.

Section Retry.
  Context {Σ : gFunctors} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable protect : E -> iProp Σ.
  Variable borrow : A -> iProp Σ.
  Local Notation result := (api_result O E).

  Variable call : binding Σ A result.
  Variable take : binding Σ unit (option E).
  Variable again : E -> binding Σ A result.

  Definition entry : binding Σ A (option E * result).
  Proof.
    refine {| run := λ a Φ,run call a (λ out,match out with
      | Returned _ => Φ (None,out)
      | Raised e => run take tt (λ saved,run (again e) a (λ r,Φ (saved,r)))
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand call with "H").
    iIntros ([x|e]) "H"; first by iApply "Hk".
    iApply (run_wand take with "H"). iIntros (saved) "H".
    iApply (run_wand (again e) with "H"). iIntros (r) "H". by iApply "Hk".
  Defined.

  Lemma realize :
    realizable call -> realizable take -> (∀ e,realizable (again e)) -> realizable entry.
  Proof.
    iIntros (Hcall Htake Hnext a Φ) "H". iMod (Hcall a _ with "H") as ([x|e]) "H".
    - by iExists (None,Returned x).
    - iMod (Htake tt _ with "H") as (saved) "H".
      iMod (Hnext e a _ with "H") as (r) "H". by iExists (saved,r).
  Qed.

  Variable first : A -> effect W O E.
  Variable transfer : E -> W -> W -> Prop.
  Variable second : E -> A -> effect W O E.
  Local Notation action a := (retry (first a) transfer (λ e,second e a)).

  Definition take_spec :=
    (□ ∀ e w,runtime w (Some e) -∗ run take tt (λ saved,
      ⌜saved = Some e⌝ ∗ protect e ∗ ∃ t,⌜transfer e w t⌝ ∗ runtime t None))%I.

  Definition post a w (reply : option E * result) :=
    (∃ t,⌜action a reply.1 w reply.2 t⌝ ∗ borrow a ∗
      accepted_ref protect reply.1 ∗ success_refs hold reply.2 ∗ runtime t (pending reply.2))%I.

  (* The old exception root remains framed while the retried operation
     runs. The caller gets it even if that operation fails as well. *)
  Theorem implement a w :
    loan_operation runtime borrow hold first call -∗ take_spec -∗
    (∀ e,loan_operation runtime borrow hold (second e) (again e)) -∗
    borrow a -∗ runtime w None -∗ run entry a (post a w).
  Proof.
    iIntros "#Hcall #Htake Hagain Ha Hw".
    iApply (run_wand call with "(Hcall Ha Hw)"). iIntros ([x|e]) "H".
    - iDestruct "H" as (t Hfirst) "[[Ha Hx] Hw]".
      iExists t. iFrame. iPureIntro. split; first by exists x. done.
    - iDestruct "H" as (mid Hfirst) "[[Ha _] Hw]".
      iApply (run_wand take with "(Htake Hw)"). iIntros (saved) "[-> [He H]]".
      iDestruct "H" as (fresh Hmove) "Hw". iSpecialize ("Hagain" $! e).
      iApply (run_wand (again e) with "(Hagain Ha Hw)"). iIntros (r) "H".
      iDestruct "H" as (t Hsecond) "[[Ha Hr] Hw]".
      iExists t. iFrame. iPureIntro. by exists mid,fresh.
  Qed.
End Retry.
