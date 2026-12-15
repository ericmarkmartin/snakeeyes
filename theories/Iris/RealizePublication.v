From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Loan Publication OptionalPublication Reference
  StatusOutput Realization RealizeEffects.

Section Loans.
  Context {Σ : gFunctors} {A B C D : Type}.

  Lemma realize_identity : realizable (identity_binding (Σ := Σ) (A := A)).
  Proof. iIntros (x Φ) "H". by iExists x. Qed.

  Lemma realize_pair (left : binding Σ A B) (right : binding Σ C D) :
    realizable left -> realizable right -> realizable (pair_binding left right).
  Proof.
    iIntros (Hl Hr [x y] Φ) "H". iMod (Hl x _ with "H") as (a) "H".
    iMod (Hr y _ with "H") as (b) "H". by iExists (a,b).
  Qed.
End Loans.

Section Publication.
  Context {Σ : gFunctors} {O E V : Type}.

  Lemma realize_logical : realizable (publish_logical (Σ := Σ) (O := O) (E := E)).
  Proof.
    iIntros ([x|e] Φ) "H"; [by iExists (Some x)|by iExists None].
  Qed.

  Lemma realize_optional absent (publish : binding Σ (api_result O E) V) :
    realizable publish -> realizable (optional_publisher absent publish).
  Proof.
    iIntros (Hpub [[x|]|e] Φ) "H".
    - by iApply (Hpub (Returned x)).
    - by iExists absent.
    - by iApply (Hpub (Raised e)).
  Qed.
End Publication.

Section Output.
  Context {Σ : gFunctors} {A R V H O : Type}.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable status : R -> Z.
  Variable item : R -> option O.

  Lemma realize_status_publisher (publish : binding Σ R V) :
    realizable publish -> realizable (status_publisher status publish).
  Proof.
    iIntros (Hpub out Φ) "H". iMod (Hpub out _ with "H") as (v) "H".
    by iExists (status out,v).
  Qed.

  (* Keep the handle separate from the status. Dropping it here would
     prevent a caller from taking ownership or releasing it on failure. *)
  Lemma run_status_output (entry : binding Σ A (Z * V)) a Φ :
    realizable entry ->
    run (status_output denotes owns status item entry) a Φ ==∗ ∃ out v,
      optional_owned denotes owns (item out) v ∗ Φ out.
  Proof.
    iIntros (Hentry) "H". iMod (Hentry a _ with "H") as ([s v]) "H".
    iDestruct "H" as (out _) "H". by iExists out,v.
  Qed.

  Lemma realize_status_output (entry : binding Σ A (Z * V)) :
    realizable entry -> realizable (status_output denotes owns status item entry).
  Proof.
    iIntros (Hentry a Φ) "H".
    iMod (run_status_output _ a Φ Hentry with "H") as (out v) "[_ H]". by iExists out.
  Qed.
End Output.
