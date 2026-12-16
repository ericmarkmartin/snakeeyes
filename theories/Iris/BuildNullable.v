From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text SequenceStorage BuilderProfile BuildValue
  BuildFormat BuildTags ObjectBuild.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication ObjectCall BuildValue
  Realization RealizeEffects RealizeResult BuildTags ObjectReserve BuildNull.

Section Branch.
  Context {Σ : gFunctors} `{EqDecision Handle} {V : Type}.
  Variable null : Handle.
  Variable regular : binding Σ (text * list Handle) V.
  Variable missing : binding Σ unit V.

  (* A single null may enter the exception path only for one
     ungrouped object unit. Other shapes use the ordinary decoder. *)
  Definition branch : binding Σ (text * list Handle) V.
  Proof.
    refine {| run := λ q Φ, if bool_decide (q.2 = [null])
      then (⌜∃ mode, parse q.1 = Some (Automatic,[mode])⌝ ∗ run missing tt Φ)%I
      else run regular q Φ |}.
    iIntros (q Φ Ψ). case_bool_decide.
    - iIntros "[$ H] Hk". by iApply (run_wand with "H Hk").
    - iIntros "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_branch :
    realizable regular -> realizable missing -> realizable branch.
  Proof.
    iIntros (Hr Hm q Φ). rewrite /branch /=. case_bool_decide.
    - iIntros "[_ H]". by iApply Hm.
    - by iApply Hr.
  Qed.

  Lemma missing_word s mode Φ :
    accepts Automatic [mode] s -> run missing tt Φ -∗ run branch (s,[null]) Φ.
  Proof.
    intros Hs. rewrite /branch /= bool_decide_true; last done.
    iIntros "$". iPureIntro. exists mode. by apply parse_exact.
  Qed.
End Branch.

Section Service.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id), EqDecision Handle} {P V : Type}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system : Id.
  Variable null : Handle.
  Variable read : binding Σ Handle Id.
  Variable give : binding Σ (api_result Id Id) V.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> Id -> iProp Σ.
  Local Notation ordinary := (raw policy γ η ρ empty none read give).
  Local Notation error := (fallback γ ρ system).
  Local Notation runtime := (state policy γ η ρ empty none system).
  Local Notation profile := (model policy empty none system).
  Definition nullable := branch null ordinary (publish_binding error give).
  Definition entry := owned_binding (E:=Id) denotes owns nullable.

  Lemma realize_nullable :
    realizable read -> realizable give -> realizable nullable.
  Proof.
    intros Hr Hg. apply realize_branch; first by apply realize_raw.
    apply realize_publication; [apply realize_fallback|done].
  Qed.

  Lemma realize_entry :
    realizable read -> realizable give ->
    realizes_with entry (λ out, ∃ v, result_reference denotes owns out v)%I.
  Proof. intros Hr Hg. by apply realize_reference, realize_nullable. Qed.

  Lemma regular_words s vs Φ :
    (∀ Ψ, run read null Ψ -∗ False) -∗
    run ordinary (s,vs) Φ -∗ run nullable (s,vs) Φ.
  Proof.
    iIntros "Hnull H". rewrite /nullable /branch /=. case_bool_decide as Hnull; last done.
    subst vs. iEval (rewrite /raw /decode /=) in "H".
    destruct (parse s) as [[how tags]|]; last by iDestruct "H" as "[]".
    iDestruct "H" as "[_ H]". iExFalso. by iApply "Hnull".
  Qed.

  Theorem implements_null :
    publication_spec runtime (root γ) denotes owns give -∗
    null_spec profile runtime (λ s how tags, ⌜accepts how tags s⌝)
      (λ vs args, ⌜vs = args⌝) null entry.
  Proof.
    iIntros "#Hgive !>" (s vs mode w saved) "%Hs -> Hw".
    iApply (missing_word null ordinary (publish_binding error give) s mode _ Hs).
    iApply (publish_run runtime (root γ) denotes owns error give tt (null_input profile saved) w
      (λ _ _, ⌜accepts Automatic [mode] s⌝ ∗ ⌜[null] = [null]⌝)%I with "Hgive").
    iPoseProof (run_fallback policy γ η ρ empty none system w saved with "Hw") as "H".
    iApply (run_effect_wand with "H"). by iIntros (out after _) "$".
  Qed.
End Service.
