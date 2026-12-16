From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects SequenceStorage BuilderProfile
  BuildValue ObjectBuild BuildNull.
From SnakeEyes.Iris Require Import Contract Effects Methods Realization Ownership GraphIndicator
  BuilderState PackState ObjectReserve.

Section Fallback.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Local Notation profile := (model policy empty none system).
  Local Notation runtime := (state policy γ η ρ empty none system).
  Local Notation probe := (graph_probe (Id:=Id) ρ).
  Local Notation put := (graph_raise γ ρ).
  Local Notation extra := (sequence_extra policy γ η).

  (* Probe the indicator before deciding whether to install an error.
     A saved exception takes the read-only path, including when the
     reserved exception has exactly the same identity. *)
  Definition fallback : binding Σ unit (api_result Id Id).
  Proof.
    refine {| run := λ _ Φ, run probe tt (λ saved,
      match saved with
      | Some e => Φ (Raised e)
      | None => run put (Some system) (λ _, Φ (Raised system))
      end) |}.
    iIntros (_ Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([e|]) "H".
    - by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_fallback : realizable fallback.
  Proof.
    iIntros ([] Φ) "H". iMod (realize_probe ρ tt _ with "H") as ([e|]) "H".
    - by iExists (Raised e).
    - iMod (realize_raise γ ρ _ _ with "H") as (_) "H". by iExists (Raised system).
  Qed.

  Lemma run_fallback w saved :
    runtime w saved -∗ run_effect runtime fallback tt (null_input profile saved) w
      (λ out _, success_refs (root γ) out).
  Proof.
    iIntros "[[Hw Hcache] [Hnone Hsys]]".
    iEval (rewrite builder_graph) in "Hw".
    iPoseProof (graph_probe_spec γ ρ sequence_heap extra w saved with "Hw") as "H".
    iApply (run_wand probe with "H"). iIntros (seen) "[-> Hw]".
    destruct saved as [e|].
    - iEval (rewrite -builder_graph) in "Hw". iExists w.
      iFrame "Hw Hcache Hnone Hsys". done.
    - iAssert (⌜live (sequence_heap w) system⌝)%I as %Hsys.
      { iDestruct "Hw" as "[(%rs & Hs & _) _]". by iApply (root_live with "Hs Hsys"). }
      iPoseProof (graph_raise_spec γ ρ sequence_heap extra w None system Hsys with "Hw") as "H".
      iApply (run_wand put with "H"). iIntros (_) "Hw".
      iEval (rewrite -builder_graph) in "Hw". iExists w.
      iFrame "Hw Hcache Hnone Hsys". iPureIntro. by exists system.
  Qed.

  Lemma null_execution w saved :
    runtime w saved ==∗ runtime w (Some (pending_or_system system saved)).
  Proof.
    iIntros "Hw". iPoseProof (run_fallback w saved with "Hw") as "H".
    iMod (realize_fallback tt _ with "H") as (out) "H".
    iDestruct "H" as (after Hstep) "[_ Hw]".
    apply (null_exact policy empty none system saved w) in Hstep as [-> ->]. done.
  Qed.
End Fallback.
