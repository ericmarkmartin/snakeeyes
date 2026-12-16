From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Effects Construction SequenceStorage
  BuilderProfile Packing BuildValue ObjectBuild.
From SnakeEyes.Iris Require Import Contract Ownership RootList Argument Effects Methods
  GraphHandles Realization RealizeEffects PackState PackBuilder ObjectReserve.

Section Build.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Local Notation items := (list (ownership * Id)).
  Local Notation result := (api_result Id Id).
  Local Notation store := (state policy γ η ρ empty none system).
  Local Notation hold := (root γ).
  Local Notation moved := (inputs Transfer).
  Local Notation make := (PackBuilder.build policy γ η ρ empty).
  Local Notation job := (binding Σ items result).

  (* All tuple slots acquire their references before publication.
     Transfer roots are surrendered on both exits. A successful build
     already installed the edges. On error, disposal retains the error. *)
  Definition collect : job :=
    cleanup_binding (reindex_binding make (λ args : items, args.*2))
      (reindex_binding (discard γ) moved).

  Lemma realize_collect : realizable collect.
  Proof.
    apply realize_cleanup; apply realize_reindex; [apply realize_build|apply realize_discard].
  Qed.

  Lemma collect_spec (args : items) w :
    items_live w args.*2 -> list_roots γ (moved args) -∗ store w None -∗
    run_effect store collect args (packing policy empty args.*2) w
      (λ out _, success_refs hold out).
  Proof.
    iIntros (Hlive) "Hm [Hw Hr]".
    iPoseProof (run_build policy γ η ρ empty _ _ Hlive with "Hw") as "H".
    iApply (run_wand make with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hout Hw]".
    iPoseProof (discard_roots policy γ η ρ empty none system _ _ _ with "Hm [Hw Hr]") as "H";
      first by iFrame.
    iApply (run_wand with "H"). iIntros (_) "Hw". iExists after. by iFrame.
  Qed.

  (* A lone N returns exactly the transferred root. A lone O or
     empty format creates an independent root for its result. *)
  Definition single (mode : ownership) x (Φ : result -> iProp Σ) :=
    match mode with
    | Retain => run (graph_pin γ) (Some x) (λ _, Φ (Returned x))
    | Transfer => Φ (Returned x)
    end.

  Definition construct : binding Σ (grouping * items) result.
  Proof.
    refine {| run := λ q Φ,
      match q.1, q.2 with
      | Automatic, [] => single Retain none Φ
      | Automatic, [(mode,x)] => single mode x Φ
      | _, args => run collect args Φ
      end |}.
    iIntros ([how args] Φ Ψ) "H Hk". destruct how; last by iApply (run_wand collect with "H Hk").
    destruct args as [|[mode x] [|a args]]; last by iApply (run_wand collect with "H Hk").
    - iApply (run_wand (graph_pin γ) with "H"). iIntros (_) "H". by iApply "Hk".
    - destruct mode; last by iApply "Hk".
      iApply (run_wand (graph_pin γ) with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_construct : realizable construct.
  Proof.
    iIntros ([how args] Φ) "H". destruct how; last by iApply (realize_collect args).
    destruct args as [|[mode x] [|a args]]; last by iApply (realize_collect ((mode,x) :: a :: args)).
    - iMod (realize_pin γ (Some none) _ with "H") as (_) "H". by iExists (Returned none).
    - destruct mode; last by iExists (Returned x).
      iMod (realize_pin γ (Some x) _ with "H") as (_) "H". by iExists (Returned x).
  Qed.

  Theorem construct_spec how (args : items) w :
    items_live w args.*2 -> list_roots γ (moved args) -∗ store w None -∗
    run_effect store construct (how,args) (execution policy empty none how args) w
      (λ out _, success_refs hold out).
  Proof.
    destruct how; last by apply collect_spec.
    destruct args as [|[mode x] [|a args]]; last by apply collect_spec.
    - iIntros (_) "_ [Hw [Hnone Hsys]]".
      iPoseProof (item_live policy γ η ρ empty) as "#Hlive".
      iDestruct ("Hlive" with "Hnone Hw") as %Hnone.
      iApply (return_live policy γ η ρ empty none system _ _ _ Hnone with "[Hw Hnone Hsys]");
        first by iFrame.
      iIntros "Hx Hw". iExists w. by iFrame.
    - iIntros (Hlive) "Hm Hw". destruct mode.
      + iApply (return_live policy γ η ρ empty none system x w _ with "Hw");
          first by apply Hlive; left.
        iIntros "Hx Hw". iExists w. by iFrame.
      + iDestruct "Hm" as "[Hx _]". iExists w. by iFrame.
  Qed.
End Build.
