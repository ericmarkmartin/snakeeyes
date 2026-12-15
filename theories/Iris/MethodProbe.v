From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodProbe.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodComparison
  MethodInvocation RootedOperation.

Section Probe.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation target := (method_target Id).
  Local Notation result := (api_result Id E).
  Local Notation value := (binding Σ Id result).
  Local Notation on_target := (binding Σ (Id * target) result).
  Local Notation on_miss := (binding Σ (Id * option E) result).
  Local Notation refs := (success_refs hold).

  (* The target branch consumes the capture. The other branch receives
     the pending error, if one was raised by the descriptor. *)
  Definition prepared_spec (action : Id -> target -> effect W Id E)
      (entry : on_target) : iProp Σ :=
    (□ ∀ x t w, hold x -∗ captured t -∗ runtime w None -∗
      run_effect runtime entry (x,t) (action x t) w (λ out _, hold x ∗ refs out))%I.

  Definition unresolved_spec (action : Id -> option E -> effect W Id E)
      (entry : on_miss) : iProp Σ :=
    (□ ∀ x err w, hold x -∗ runtime w err -∗
      run_effect runtime entry (x,err) (action x err) w (λ out _, hold x ∗ refs out))%I.

  Definition probe_binding (read : binding Σ Id (option Id))
      (prepare : Id -> binding Σ Id (api_result target E))
      (ready : on_target) (missing : on_miss) : value.
  Proof.
    refine {| run := λ x Φ, run read x (λ d, match d with
    | None => run missing (x,None) Φ
    | Some obj => run (prepare obj) x (λ first, match first with
      | Returned t => run ready (x,t) Φ
      | Raised e => run missing (x,Some e) Φ
      end)
    end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([d|]) "H".
    - iApply (run_wand with "H"). iIntros ([t|e]) "H"; by iApply (run_wand with "H Hk").
    - by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_probe key found failed read prepare ready missing :
    special_read_spec methods runtime hold key read -∗
    (□ ∀ d, prepare_spec methods runtime (logical_receiver hold) captured key d (prepare d)) -∗
    prepared_spec found ready -∗ unresolved_spec failed missing -∗
    rooted_operation runtime hold (probe_method methods key found failed)
      (probe_binding read prepare ready missing).
  Proof.
    iIntros "#Hread #Hprepare #Hready #Hmissing !>" (x w) "Hx Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (d) "(%Hlookup & Hx & Hw)".
    rewrite /run_effect /probe_method -Hlookup. destruct d as [d|].
    - iPoseProof ("Hprepare" $! d x x w with "[] [Hx] Hw") as "H"; [by iPureIntro|by iFrame|].
      iApply (run_wand with "H"). iIntros (first) "Hget".
      iDestruct "Hget" as (mid Hprep) "([[_ Hx] Htarget] & Hw)".
      destruct first as [t|e].
      + iApply (run_wand ready with "(Hready Hx Htarget Hw)"). iIntros (out) "Hout".
        iDestruct "Hout" as (after Hcall) "[Hrefs Hw]". iExists after. iFrame.
        iPureIntro. by exists (Returned t), mid.
      + iApply (run_wand missing with "(Hmissing Hx Hw)"). iIntros (out) "Hout".
        iDestruct "Hout" as (after Hcall) "[Hrefs Hw]". iExists after. iFrame.
        iPureIntro. by exists (Raised e), mid.
    - by iApply ("Hmissing" with "Hx Hw").
  Qed.

  Definition invoke_empty_binding (call : binding Σ target result) drop : on_target :=
    reindex_binding (cleanup_binding call drop) snd.

  Lemma implement_invoke_empty call drop :
    target_call_spec methods runtime hold captured [] call -∗
    target_drop_spec methods runtime captured drop -∗
    prepared_spec (invoke_empty methods) (invoke_empty_binding call drop).
  Proof.
    iIntros "#Hcall #Hdrop !>" (x t w) "Hx Ht Hw".
    iPoseProof (call_and_release methods runtime hold captured [] call drop t w
      with "Hcall Hdrop Ht [] Hw") as "H"; first done.
    iApply (run_effect_wand with "H"). iIntros (out after _) "[_ Hv]". by iFrame.
  Qed.

  Definition drop_then_binding (drop : binding Σ target unit) (entry : value) : on_target.
  Proof.
    refine {| run := λ a Φ, run drop a.2 (λ _, run entry a.1 Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (u) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_drop_then action drop entry :
    target_drop_spec methods runtime captured drop -∗ rooted_operation runtime hold action entry -∗
    prepared_spec (drop_then methods action) (drop_then_binding drop entry).
  Proof.
    iIntros "#Hdrop #Hentry !>" (x t w) "Hx Ht Hw".
    iApply (run_wand drop with "(Hdrop Ht Hw)"). iIntros (u) "H".
    iDestruct "H" as (mid Hdrop) "Hw".
    iApply (run_wand entry with "(Hentry Hx Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by exists mid.
  Qed.
End Probe.
