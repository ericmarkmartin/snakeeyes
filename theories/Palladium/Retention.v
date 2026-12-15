From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length Items Tactics.
From SnakeEyes.Runtime Require Import Tracing.
From SnakeEyes.Iris Require Import SequenceClear Tracing.

(* The concrete callback has deferred collection. Clear detaches and
   releases all references without running user code in between. *)
Section Drop.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.

  Lemma finish_items γ η w rs items :
    sequence_store γ η w (detached_roots rs items) -∗ detached_refs γ items ==∗
    sequence_store γ η w rs.
  Proof.
    induction items as [|y rest IH]; iIntros "Hs Hrefs"; first done.
    iDestruct "Hrefs" as "[Hy Hrest]".
    iMod (finish_detached with "Hs Hy") as "Hs". by iApply (IH with "Hs Hrest").
  Qed.
End Drop.

Definition inspected `{Countable Id} (w : sequence_state Id) y :=
  live (objects w) y ∧
  ∀ roots, rooted (objects w) roots -> y ∈ roots -> live (sweep (objects w) roots) y.

Definition read_clear_use (n : Z) tail :=
  BindItem 0 n (Call ClearList 1 (Call InspectRecord 0 tail)).

Section Retention.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs model γ δ objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (x : Id) (w : sequence_state Id) (header : sequence_header Id)
    (items : list Id).
  Implicit Types (y : Id) (Q : postcondition Σ (sequence_state Id) Id).
  Local Notation both := (loaded γ η).
  Local Notation list_at x h xs k := (initial γ η x h ListPayload xs k).

  Lemma clear_operation y x header items k Q :
    operation_typed γ δ objects aux (hook_action fault ClearList)
      (both y x header ListPayload items k) x
      (call_post (both y x header ListPayload [] k) Q).
  Proof.
    apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite loaded_evidence) in "Henv". iDestruct "Henv" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[_ Hrow].
    iSplit.
    { iPureIntro. exists (Returned tt), (clear_payload w x header), header, items. done. }
    iIntros (r next Hr). destruct Hr as (hdr & xs & Hrow' & -> & ->).
    rewrite Hrow in Hrow'. injection Hrow' as <- <-.
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
    iMod (detach_list with "Hs Hpub") as "(Hs & Hpub & Hrefs & _)".
    iMod (finish_items with "Hs Hrefs") as "Hs".
    iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
    - rewrite state_store. iExists rs. by iFrame.
    - rewrite /call_post loaded_evidence. by iFrame.
  Qed.

  Definition inspected_locals y x header k : env :=
    (y,λ w t, ⌜inspected w t⌝%I) :: list_at x header [] k.

  (* InspectRecord can step only while y exists. The proof uses the
     independent local root, even if y is absent from every payload. *)
  Lemma inspect_operation y x header k Q :
    operation_typed γ δ objects aux (hook_action fault InspectRecord)
      (both y x header ListPayload [] k) y
      (call_post (inspected_locals y x header k) Q).
  Proof.
    apply typed_by_update. iIntros (w) "Hy [Hg Haux] Henv".
    iDestruct "Hg" as (rs) "[Hs He]".
    iDestruct (root_live with "Hs Hy") as %Hy.
    iDestruct (store_closed with "Hs") as %Hclosed. iSplit.
    { iPureIntro. by exists (Returned tt), w. }
    iIntros (r next Hr). destruct Hr as [_ [-> ->]]. iModIntro.
    iFrame "Hy". iSplitL "Hs He Haux".
    { rewrite /graph_runtime. iFrame "Haux". iExists rs. by iFrame. }
    rewrite /call_post /evidence /loaded /inspected_locals !big_sepL_cons /=.
    iDestruct "Henv" as "[_ $]". iPureIntro. split; first done.
    intros roots Hroot Hin.
    exact (proj1 (proj2 (sweep_valid _ _ Hclosed Hroot)) y Hin).
  Qed.

  Lemma retain_after_clear x header items k n y zs tail Q :
    at_index items n = Some y ->
    check (inspected_locals y x header k) zs tail Q ->
    check (list_at x header items k) zs (read_clear_use n tail) Q.
  Proof.
    intros Hhit Hnext. eapply bind_item; first congruence.
    intros z Hz. rewrite Hhit in Hz. injection Hz as <-.
    palladium_call clear_operation. palladium_call inspect_operation.
    exact Hnext.
  Qed.
End Retention.
