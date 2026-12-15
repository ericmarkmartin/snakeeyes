From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Indexed Slices.
From SnakeEyes.CAPI Require Import Size.
From SnakeEyes.Palladium Require Import Language ListPop UpdateTrace ErrorMapping
  MeasuredUpdate ForeignMeasurement.
From SnakeEyes.Examples.ListPop Require Import Operation Method UseResult.

Section Method.
  Context `{!refinedcG Σ} {W Id E Slot : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable model : slice_model W Id E.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable lookup : W -> Id -> option Slot.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable invoke : Slot -> Id -> effect W (length_value (max_int ssize_t)) E.
  Local Notation limit := (max_int ssize_t).
  Local Notation change := (delete_selected model release).
  Local Notation read := (read_selected model).

  Variable identify : W -> E -> Id.
  Variable exception : W -> Id -> Prop.
  Definition measured_method :=
    foreign_model identify limit lookup missing invoke change read exception.

  Variable x : Id.
  Variable n : Z.
  Variable w : W.
  Variable items : list Id.
  Hypothesis Hitems : contents (arrays model) ListPayload w x = Some items.
  Local Notation i := (pop_index (length items) n).
  Local Notation first := (pop_effect model release x i).
  Local Notation run := (measurement_run measured_method n n x w).
  Local Notation trace :=
    (release_trace limit lookup missing invoke change read release n n x w).

  Lemma first_selected r mid :
    first w r mid <-> update_result (read n x) (λ _, change n x) w r mid.
  Proof.
    rewrite /pop_effect !update_erase. split; intros (steps & Hrun); exists steps;
      by apply (selected_trace model release x n w items Hitems).
  Qed.

  Lemma measured_trace_exact out after :
    measured_effect release lookup missing invoke first w out after <->
    ∃ count observed, trace count out observed after.
  Proof.
    rewrite -(release_exact limit lookup missing invoke change read release).
    split; intros (r & mid & Hpop & Hnext); exists r, mid; split; try done;
      by apply first_selected.
  Qed.

  (* Preserve the concrete result encoding, the linked run in the
     observation world, and the effects of releasing the owned result.
     No injectivity of the foreign error representation is needed. *)
  Definition measured_run_post v : iProp Σ :=
    (∃ out after count observed, ⌜size_encoding v out⌝ ∗
      ⌜trace count out observed after⌝ ∗
      ⌜run count (length_result (identify_result identify observed out)) observed⌝ ∗
      runtime after (Effects.pending out))%I.

  Theorem measured_post_exact v :
    measured_post runtime release lookup missing invoke first w v ⊣⊢ measured_run_post v.
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (out after Hv Hrun) "Hw".
      apply measured_trace_exact in Hrun as (count & observed & Htrace).
      iExists out, after, count, observed. iFrame "Hw". iPureIntro. split; first done.
      split; first done. by eapply observe_release.
    - iIntros "H". iDestruct "H" as (out after count observed Hv Htrace) "[_ Hw]".
      iExists out, after. iFrame "Hw". iPureIntro. split; first done.
      apply measured_trace_exact. by exists count, observed.
  Qed.
End Method.
