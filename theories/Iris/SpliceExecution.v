From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Slices SequenceStorage
  GraphCollection GraphList GraphSplice SplicePreparation SpliceExecution.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization GraphList
  GraphListRelease SplicePreparation SpliceClient.

Section Execution.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable space : splice_capacity cfg.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation optional := (accepted_ref hold).
  Local Notation entries := (api_result (list Id) Id).
  Variable convert : binding Σ (Id * option Id) entries.
  Variable drop : binding Σ Id unit.
  Variable base : slice_model state Id Id.
  Variable domain : Id -> option Id -> Prop.
  Variable step : gmultiset Id -> Id -> state -> state.
  Local Notation m := (GraphSplice.model cfg space base).
  Local Notation prep := (spec cfg space γ η δ ζ base domain convert).
  Local Notation policy := (drops cfg γ η δ ζ (transition step) drop).
  Local Notation compute := (evaluate cfg space step).
  Implicit Types (w mid : state) (rs : gmultiset Id) (x : Id) (i j : Z)
    (h hdr : sequence_header Id) (input : option Id) (xs current : list Id).

  (* The same client can be evaluated over any deterministic
     refinement of the root-sensitive release contract. *)
  Lemma execute w rs x h xs i j input selected mid hdr current :
    realizable convert -> realizable drop ->
    domain x input -> row w x h xs ->
    prediction cfg space base w x input selected mid -> row mid x hdr current ->
    let r := compute rs x hdr current i j selected mid in
    prep -∗ policy -∗ hold x -∗ optional input -∗ store w rs None ==∗
    hold x ∗ optional input ∗ store r.2 rs (pending r.1) ∗
      ⌜list_splice m x i j input w r.1 r.2⌝.
  Proof.
    iIntros (Hconvert Hrelease Hallow Hrow Hpredict Hcur r) "Hprep Hdrop Hx Hy Hw".
    iPoseProof (run_setter cfg space γ η δ ζ convert drop base (transition step) domain
      w rs x h xs i j input Hallow Hrow with "Hprep Hdrop Hx Hy Hw") as "H".
    iMod (realize_setter cfg space γ η δ ζ convert drop Hconvert Hrelease _ _
      with "H") as (out) "H".
    iDestruct "H" as (after Htrace) "(Hx & Hy & Hw)".
    have Heq := calculated cfg space base step rs w x hdr current i j input selected mid
      out after Hpredict Hcur Htrace.
    have Hstep := erasure cfg space base (transition step) _ _ _ _ _ _ _ _ Htrace.
    rewrite /r -Heq. iModIntro. iFrame "Hx Hy Hw". done.
  Qed.

  Lemma execute_fast w rs x h xs i j input selected :
    realizable convert -> realizable drop ->
    domain x input -> row w x h xs -> fast cfg space w x xs input = Some selected ->
    let r := compute rs x h xs i j selected w in
    prep -∗ policy -∗ hold x -∗ optional input -∗ store w rs None ==∗
    hold x ∗ optional input ∗ store r.2 rs (pending r.1) ∗
      ⌜list_splice m x i j input w r.1 r.2⌝.
  Proof.
    intros Hconvert Hdrop Hallow Hrow Hfast.
    exact (execute w rs x h xs i j input selected w h xs Hconvert Hdrop Hallow Hrow
      (fast_prediction cfg space base _ _ _ _ _ _ Hrow Hfast) Hrow).
  Qed.
End Execution.
