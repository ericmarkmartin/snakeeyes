From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result CleanupTrace ParseUnits PathConversion.
From SnakeEyes.Iris Require Import Contract Realization PathConversion PathSlot PathCell CellSample.

Section Cleanup.
  Context {W O E : Type} `{!ghost_varG Σ (option O),
    !ghost_varG Σ (list (observation W O E gname))}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ps : list gname.
  Variable log : gname.
  Variable drop : binding Σ (gname * O) unit.
  Variable operation : binding Σ O (api_result O E).
  Local Notation memory := (observed runtime ps log).
  Local Notation inspect := (watch runtime ps log).

  (* Instrument the end of the release service. The callback observes
     all output cells and the pending indicator after giving up the
     root. Clearing the pointer remains the converter's next operation. *)
  Definition release : binding Σ (gname * O) unit.
  Proof.
    refine {| run := λ a Φ, run drop a (λ _, run inspect a Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (u) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition observing := converter write load release erase operation.

  Lemma ordinary x p Φ :
    run observing (Some x,p) Φ ⊣⊢ run (converter write load drop erase operation) (Some x,p) Φ.
  Proof. done. Qed.

  Theorem observing_available :
    realizable drop -> realizable operation -> realizable observing.
  Proof.
    intros Hd Ho. apply realize_converter;
      [apply write_available|apply load_available| |apply erase_available|done].
    iIntros (a Φ) "H". iMod (Hd a _ with "H") as (u) "H".
    by iApply watch_available.
  Qed.

  Variable hold : O -> iProp Σ.
  Variable release_step : O -> option E -> W -> W.
  Definition drops : iProp Σ :=
    (□ ∀ p x err w, hold x -∗ runtime w err -∗
       run drop (p,x) (λ _, runtime (release_step x err w) err))%I.

  Theorem cleanup p i x err v :
    ps !! i = Some p -> values v !! i = Some (Some x) ->
    drops -∗ hold x -∗ memory err v -∗
    run observing (None,p) (λ code,
      ⌜code = Cleaned⌝ ∗ memory err (record release_step p x err i v)).
  Proof.
    iIntros (Hp Hx) "#Hdrop Hx (Hw & Hcells & Hlog)".
    iPoseProof (run_load ps p (values v) i x Hp Hx with "Hcells") as "H".
    iApply (run_wand (PathCell.load) with "H"). iIntros (obj) "[-> Hcells]".
    iPoseProof ("Hdrop" $! p x err (world v) with "Hx Hw") as "H".
    iApply (run_wand drop with "H"). iIntros (_) "Hw".
    iPoseProof (run_watch runtime ps log (p,x) err
      (View (release_step x err (world v)) (values v) (history v))
      with "[Hw Hcells Hlog]") as "H"; first by iFrame.
    iApply (run_wand inspect with "H"). iIntros (_) "(Hw & Hcells & Hlog)".
    iPoseProof (run_erase ps p (values v) i x Hp Hx with "Hcells") as "H".
    iApply (run_wand erase with "H"). iIntros (_) "Hcells". by iFrame.
  Qed.
End Cleanup.
