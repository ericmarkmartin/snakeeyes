From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage BuilderProfile.
From SnakeEyes.Iris Require Import Contract Reference Ownership Construction GraphHandles
  BuilderState BuilderNew BuilderFill Realization.
Local Open Scope Z_scope.

Section Singleton.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable family : array_kind.
  Local Notation model := (builder_model policy).
  Local Notation state := (builder_runtime policy γ η ρ).
  Local Notation handle := (graph_handle γ).
  Local Notation make := (builder_new policy γ η ρ family).
  Local Notation set_item := (builder_fill policy γ η ρ family).
  Local Notation retain := (retain_item γ).
  Local Notation private := (private_payload γ η).
  Local Notation same := (@eq (option Id)).

  (* Follow the client order exactly. The allocation may return an
     absent handle, in which case the input has never been retained. *)
  Definition builder_one : binding Σ Id (option Id).
  Proof.
    refine {| run := λ y Φ, run make 1 (λ v, match v with
      | None => Φ None
      | Some x => run retain y (λ _, run set_item (x,0,y) (λ _, Φ (Some x)))
      end) |}.
    iIntros (y Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([x|]) "H"; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_builder_one : realizable builder_one.
  Proof.
    iIntros (y Φ) "H". iMod (realize_new policy γ η ρ family 1 _ with "H") as ([x|]) "H";
      last by iExists None.
    iMod (realize_retain_item γ y _ with "H") as (_) "H".
    iMod (realize_builder_fill policy γ η ρ family (x,0,y) _ with "H") as (_) "H".
    by iExists (Some x).
  Qed.

  (* The generic proof is independent of our allocation, ownership and
     exception policies. All four of its binding premises are discharged. *)
  Lemma run_builder_one y w :
    handle y y -∗ state w None -∗
    run builder_one y (one_post model state same handle handle family y y w).
  Proof.
    iIntros "Hy Hw".
    iPoseProof (builder_create policy γ η ρ family) as "#Hmake".
    iPoseProof (builder_fill_spec policy γ η ρ family) as "#Hset".
    iPoseProof (builder_retain policy γ η ρ) as "#Hretain".
    iPoseProof (builder_publish policy γ η ρ) as "#Hpublish".
    iPoseProof (run_one model state (@eq Z) same (λ _, emp%I) handle handle handle
      private family make set_item retain y y w 1 0 eq_refl eq_refl
      with "Hmake Hset Hretain Hpublish Hy Hw") as "H".
    iApply (run_wand make with "H"). iIntros (v) "[[-> H]|H]"; first done.
    iDestruct "H" as (x ->) "[_ H]".
    iApply (run_wand retain with "H"). iIntros (u) "[_ H]".
    iApply (run_wand set_item with "H"). by iIntros (out) "[_ H]".
  Qed.

  (* This stronger rule uses the chosen allocation policy to guarantee
     success and identify the fresh result when the budget permits. *)
  Lemma run_builder_one_fresh y w :
    1 <= payload_limit policy family -> handle y y -∗ state w None -∗
    run builder_one y (λ v, ⌜v = Some (fresh_sequence w)⌝ ∗ handle y y ∗
      handle (fresh_sequence w) (fresh_sequence w) ∗ ∃ after,
        ⌜contents (arrays model) family after (fresh_sequence w) = Some [y]⌝ ∗
        state after None)%I.
  Proof.
    iIntros (Hlim) "Hy Hw".
    have Hsize : size_failure policy family 1 = None by apply size_accepted; lia.
    iPoseProof (run_new_slots policy γ η ρ family w 1 Hsize with "Hw") as "H".
    iApply (run_wand make with "H"). iIntros (v) "(-> & Hb & Hw)".
    iPoseProof (builder_retain policy γ η ρ) as "#Hretain".
    iApply (run_wand retain with "(Hretain Hy Hw)"). iIntros (u) "(_ & Hy & Hin & Hw)".
    iPoseProof (builder_fill_spec policy γ η ρ family) as "#Hset".
    iPoseProof ("Hset" $! _ 0 _ _ _ 0 _ _ with "[//] Hb Hin Hw") as "H".
    iApply (run_wand set_item with "H"). iIntros (out) "H".
    iDestruct "H" as (updated after Hfill) "[Hb Hw]".
    destruct (fill_singleton _ _ _ _ _ _ _ _ Hfill) as [-> [-> _]].
    iPoseProof (builder_publish policy γ η ρ) as "#Hpublish".
    iDestruct ("Hpublish" $! family _ _ [y] after None with "Hb Hw") as "(%Hxs & Hx & Hw)".
    iSplit; first done. iFrame "Hy Hx". iExists after. by iFrame.
  Qed.
End Singleton.
