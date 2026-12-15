From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract ObjectCall Realization.

(* Preserve the returned handle and its ownership when extracting a
   witness from a logical binding. This is needed for clients that keep
   the new reference across another call or explicitly release it. *)
Section Publication.
  Context {Σ : gFunctors} {A V H O E : Type}.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.

  Lemma run_owned (entry : binding Σ A V) a Φ :
    realizable entry ->
    run (owned_binding (E := E) denotes owns entry) a Φ ==∗
    ∃ out v, result_reference denotes owns out v ∗ Φ out.
  Proof.
    iIntros (Hentry) "H". iMod (Hentry a _ with "H") as (v) "H".
    iDestruct "H" as (out) "H". by iExists out,v.
  Qed.
End Publication.
