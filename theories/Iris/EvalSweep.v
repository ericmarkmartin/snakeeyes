From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CheckGraph
  Evaluation EvalScene EvalTrace.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition
  RegisteredResult RegisteredSweep EvalInputs.

Definition inputs k := occurrences (input k).
Definition active k := at_return (inputs k) (outcome k).
Definition remaining k := after_close (inputs k) (outcome k).
Definition held k := sweep pool (active k).
Definition retired_pool k := sweep (held k) (remaining k).
Definition plain : object_record nat := ObjectRecord 0 Ordinary ∅ [].

(* Neither the transient function nor any of the lookup-only
   references survive a sweep with the returned marker as a root.
   After closing that reference, the marker becomes a candidate. *)
Lemma before_close :
  candidates pool (active InstallModule) !! function_id = Some plain ∧
  candidates pool (active InstallModule) !! replacement = Some plain ∧
  live (held InstallModule) new_marker.
Proof. split; last split; try apply check_live_exact; by vm_compute. Qed.

Lemma marker_dropped :
  candidates (held InstallModule) (remaining InstallModule) !! new_marker = Some plain.
Proof. by vm_compute. Qed.

(* The pending error and unchanged input occurrences remain roots.
   A function returned by dispatch first outlives its transient loan.
   A code alias still has its original root after the caller closes. *)
Lemma contrasting_lifetimes :
  live (retired_pool MissingArgument) arity_error ∧
  live (retired_pool Alias) global_id ∧
  live (held ReturnFunction) function_id ∧
  live (retired_pool ReturnCode) code_id ∧
  candidates (held ReturnFunction) (remaining ReturnFunction) !! function_id = Some plain.
Proof. repeat split; try apply check_live_exact; by vm_compute. Qed.

Section Sweep.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation facts h := (group_facts γ (records h)).
  Local Notation store h := (counted γ h η).
  Local Notation result h := (returned γ h η).

  Theorem trace k :
    facts pool -∗ result pool (inputs k) (outcome k) (final k) ==∗
      facts (retired_pool k) ∗
      store (retired_pool k) (close_with drop (outcome k) (final k))
        (inputs k) (pending (outcome k)) ∗
      retired_facts γ (candidates pool (active k)) ∗
      retired_facts γ (candidates (held k) (remaining k)).
  Proof. exact (sweep_close γ η drop pool (final k) (inputs k) (outcome k)). Qed.

  Local Notation k := InstallModule.

  Definition retained_marker :=
    (facts (held k) ∗ root γ new_marker ∗ store (held k) (final k) (active k) None ∗
      retired γ function_id ∗ retired γ replacement)%I.

  Theorem keep_marker :
    facts pool -∗ result pool (inputs k) (outcome k) (final k) ==∗ retained_marker.
  Proof.
    destruct before_close as (Hfn & Hdict & _).
    iIntros "Hfacts Hr".
    iMod (sweep_returned γ η pool (final k) (inputs k) (outcome k)
      with "Hfacts Hr") as "(Hfacts & [Hr Hw] & #Hd)".
    iModIntro. rewrite /retained_marker. iFrame "Hfacts Hr Hw". iSplit.
    - by iApply (retired_member _ _ _ _ Hfn with "Hd").
    - by iApply (retired_member _ _ _ _ Hdict with "Hd").
  Qed.

  Theorem retire_marker :
    retained_marker ==∗
      facts (retired_pool k) ∗ store (retired_pool k) (drop new_marker None (final k))
        (inputs k) None ∗ retired γ function_id ∗ retired γ replacement ∗ retired γ new_marker.
  Proof.
    iIntros "(Hfacts & Hr & Hw & Hfn & Hdict)".
    iMod (close_returned γ η drop (held k) (final k) (inputs k) (outcome k)
      with "Hfacts [Hr Hw]") as "(Hfacts & Hw & Hd)"; first by iSplitL "Hr".
    iModIntro. iFrame "Hfacts Hw Hfn Hdict".
    by iApply (retired_member _ _ _ _ marker_dropped with "Hd").
  Qed.
End Sweep.
