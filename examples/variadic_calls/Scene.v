From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects StackScene StackTrace.
From SnakeEyes.Iris Require Import Ownership RootList Methods StackState StackTrace AreaLedger.

Section Scenario.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Local Existing Instance objects_rootsG.
  Variable γ : object_names.
  Variable η χ : gname.
  Local Notation runtime := (state γ η χ).
  Local Notation hold := (root γ).

  Definition outputs m : iProp Σ :=
    match m with
    | Normal => (hold 6 ∗ hold 6)%I
    | NoSpace | SixFault => hold 6
    | LookupFault | BodyFault => emp%I
    end.

  (* A successful first call leaves an additional root independent of
     the two input loans. Keep this root throughout the second call,
     including when it exits through a failure. *)
  Theorem run_pair m :
    runtime (start m) None -∗ hold 6 -∗ hold 9 ==∗
    runtime (final m) (pending (returned m)) ∗ hold 6 ∗ hold 9 ∗ outputs m.
  Proof.
    iIntros "Hw Hx Hn".
    iMod (execute γ η χ _ with "Hw Hx Hn") as "(Hw & Hx & Hn & Hfirst)".
    have Hex := execution m. unfold finish in Hex.
    destruct (method_run (start m)) as [[x|e] w] eqn:Hfirst.
    - iMod (execute γ η χ w with "Hw Hx Hn") as "(Hw & Hx & Hn & Hsecond)".
      cbn [fst snd] in Hex. rewrite Hex. iModIntro. iFrame "Hw Hx Hn".
      destruct m; inversion Hfirst; subst; by iFrame.
    - cbn [fst snd] in Hex. inversion Hex; subst. iModIntro. iFrame "Hw Hx Hn".
      destruct m; inversion Hfirst; done.
  Qed.

  Lemma no_extra_buffer m n :
    runtime (final m) (pending (returned m)) -∗ lease χ n -∗ False.
  Proof. exact (balanced_areas γ η χ (final m) (pending (returned m)) n eq_refl). Qed.
End Scenario.

(* An end-to-end Iris update from an empty graph context, without
   postulating the lookup, callback, argument buffer or entry specs. *)
Theorem scenario `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)} m :
  ⊢ |==> ∃ γ η χ,
    state γ η χ (final m) (pending (returned m)) ∗
    root γ 6 ∗ root γ 9 ∗ outputs γ m.
Proof.
  iMod (initialize m [6;9]) as (γ η χ) "[Hw Hxs]".
  - constructor; [apply self_live|constructor; [apply name_live|done]].
  - iDestruct "Hxs" as "(Hx & Hn & _)".
    iMod (run_pair γ η χ m with "Hw Hx Hn") as "H".
    iExists γ,η,χ. done.
Qed.
