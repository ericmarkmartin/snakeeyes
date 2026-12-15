From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference GraphHandles GraphIndicator
  GraphRoots Realization.

(* The success path may return a referenced object or a scalar. The
   exception path always transfers a reference into the indicator. *)
Section Replies.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)} {A : Type}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable object : A -> option Id.
  Local Notation result := (api_result A Id).

  Definition reply_target (out : result) :=
    match out with Returned a => object a | Raised e => Some e end.

  Definition reply_root (out : result) :=
    match out with Returned a => indicator_root γ id (object a) | Raised _ => emp%I end.

  Definition graph_reply : binding Σ result result.
  Proof.
    refine {| run := λ out Φ, match out with
      | Returned a => run (graph_pin γ) (object a) (λ _, Φ out)
      | Raised e => run (graph_raise γ ρ) (Some e) (λ _, Φ out)
      end |}.
    iIntros ([a|e] Φ Ψ) "H Hk";
      iApply (run_wand with "H"); iIntros (_) "H"; by iApply "Hk".
  Defined.

  Lemma realize_graph_reply : realizable graph_reply.
  Proof.
    iIntros ([a|e] Φ) "H".
    - iMod (realize_pin γ (object a) _ with "H") as (_) "H". by iExists (Returned a).
    - iMod (realize_raise γ ρ (Some e) _ with "H") as (_) "H". by iExists (Raised e).
  Qed.

  Context {W : Type}.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation runtime := (indicator_runtime γ ρ heap extra).

  Lemma run_graph_reply w out :
    (∀ x, reply_target out = Some x -> live (heap w) x) ->
    runtime w None -∗ run graph_reply out (λ r,
      ⌜r = out⌝ ∗ reply_root r ∗ runtime w (pending_error r))%I.
  Proof.
    iIntros (Hlive) "Hw". destruct out as [a|e].
    - iPoseProof (graph_promote_spec γ heap (indicator_state ρ extra)) as "#Hpin".
      iPoseProof ("Hpin" $! (object a) (object a) w None with "[] Hw") as "H".
      { iPureIntro. simpl in Hlive.
        destruct (object a); [split; [by apply Hlive|done]|done]. }
      iApply (run_wand (graph_pin γ) with "H"). iIntros (v) "[Hr Hw]".
      iDestruct (reference_exact with "Hr") as "[_ Hr]". by iFrame.
    - iPoseProof (graph_raise_spec γ ρ heap extra w None e (Hlive _ eq_refl) with "Hw") as "H".
      iApply (run_wand (graph_raise γ ρ) with "H"). iIntros (_) "Hw". by iFrame.
  Qed.
End Replies.
