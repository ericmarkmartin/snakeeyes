From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedGraph.

(* Use the exact base count and the indicator together as tracing
   roots. This form is for graph workers with a fixed reserve.
   Metadata indexed by the heap needs its own transfer proof. *)
Section Trace.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable reserve : iProp Σ.
  Local Notation state := (counted_state γ ρ id (λ _, reserve)).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (err : option Id).

  Definition tracked h rs err :=
    (state h rs err ∗ group_facts γ (records h))%I.

  Theorem counted_sweep h rs err :
    let roots := with_indicator rs err in
    tracked h rs err ==∗
    tracked (sweep h roots) rs err ∗ retired_facts γ (candidates h roots).
  Proof.
    iIntros (roots) "[(Hs & He & Hreserve) Hfacts]".
    iMod (trace_sweep γ h roots with "[$Hs $Hfacts]") as "([Hs Hfacts] & Hdead & _)".
    iModIntro. by iFrame.
  Qed.
End Trace.
