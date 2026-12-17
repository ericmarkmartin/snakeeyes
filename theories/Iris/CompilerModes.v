From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Compilation CompilerStages
  CompilerModes EffectRefinement.
From SnakeEyes.Iris Require Import Contract Bind Loan UnaryRefinement Realization
  Compilation CompileAt.

Section Selection.
  Context {Σ : gFunctors} {A B M K : Type}.
  Variable decode : M -> K.
  Variable calls : K -> binding Σ A B.

  (* A selector is a pure value supplied by the caller. All effects
     of accepting or rejecting it belong to the selected service. *)
  Definition choose := dispatch (λ a : A * M,invoke (calls (decode a.2)) a.1 finish).

  Lemma realize : (∀ k,realizable (calls k)) -> realizable choose.
  Proof. intros H [a selector] Φ. apply (H (decode selector) a Φ). Qed.
End Selection.

Section Family.
  Context {Σ : gFunctors} {W O E S M : Type}.
  Variable f : family W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable mode : M -> option start -> Prop.
  Local Notation args := (pair_resources bytes bytes).
  Local Notation result := (api_result O E).

  Definition spec (entry : binding Σ (S * S * M) result) :=
    (□ ∀ flag kind,⌜mode flag kind⌝ -∗ unary_spec runtime args
      (f kind) (fixed entry flag))%I.

End Family.

Section Modes.
  Context {Σ : gFunctors} {W O E S M : Type}.
  Variable f : family W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable mode : M -> option start -> Prop.
  Local Notation args := (pair_resources bytes bytes).
  Local Notation result := (api_result O E).

  Local Notation selected g := (spec g runtime bytes mode).

  Lemma projection {A T} (m : compiler W A O E T) entry :
    compile_spec m runtime bytes mode entry ⊣⊢
    selected (CompilerModes.project m) entry.
  Proof. apply at_modes. Qed.

  Lemma use_mode entry flag kind :
    mode flag kind -> selected f entry -∗ unary_spec runtime args (f kind) (fixed entry flag).
  Proof. iIntros (Hflag) "#H". by iApply "H". Qed.

  Lemma refine (g : family W O E) entry :
    (∀ k a,refines (f k a) (g k a)) ->
    selected f entry -∗ selected g entry.
  Proof.
    intros Hstep. iIntros "#H !>" (flag kind Hv).
    iApply (unary_refines runtime args _ _ _ (Hstep kind)). by iApply "H".
  Qed.

  Variable decode : M -> option start.
  Variable calls : option start -> binding Σ (S * S) result.

  Theorem from_services :
    (∀ flag kind,mode flag kind -> decode flag = kind) ->
    (□ ∀ kind,unary_spec runtime args (f kind) (calls kind)) -∗ selected f (choose decode calls).
  Proof.
    intros Hdecode. iIntros "#H !>" (flag kind Hv).
    rewrite -(Hdecode flag kind Hv). iIntros "!>" (a x w) "Ha Hw".
    iPoseProof ("H" $! (decode flag)) as "#Hcall".
    by iApply ("Hcall" $! a x w with "Ha Hw").
  Qed.

  Theorem implement :
    (∀ flag kind,mode flag kind -> decode flag = kind) ->
    (∀ kind,⊢ unary_spec runtime args (f kind) (calls kind)) ->
    ⊢ selected f (choose decode calls).
  Proof.
    intros Hdecode Hservices. iApply (from_services Hdecode).
    iIntros "!>" (kind). by iApply Hservices.
  Qed.
End Modes.
