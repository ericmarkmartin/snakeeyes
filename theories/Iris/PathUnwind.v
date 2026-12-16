From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result CleanupTrace ParseUnits PathConversion.
From SnakeEyes.Iris Require Import Contract Realization PathConversion PathSlot PathCell CellSample PathWatch ParseUnits ParseConverters.

Section Converters.
  Context {W O E C Old : Type} `{!ghost_varG Σ (option O),
    !ghost_varG Σ (list (observation W O E gname))}.
  Local Notation D := (C * gname * Old)%type.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ps : list gname.
  Variable log : gname.
  Variable drop : binding Σ (gname * O) unit.
  Variable operation : C -> binding Σ O (api_result O E).
  Local Notation memory := (observed runtime ps log).
  Local Notation instrumented := (λ c, observing runtime ps log drop (operation c)).
  Local Notation original := (λ c, converter write load drop erase (operation c)).

  (* Conversion itself has exactly the same semantics. Only null-input
     calls on the failure path now run the observer. *)
  Lemma walk_ordinary (ds : list D) xs K :
    walk (visit_path (O:=O) (E:=E) instrumented) ds (Some <$> xs) K ⊣⊢
    walk (visit_path (O:=O) (E:=E) original) ds (Some <$> xs) K.
  Proof.
    revert xs K. induction ds as [|d ds IH]; intros [|x xs] K; try done.
    iSplit; iIntros "H"; iApply (run_wand with "H");
      iIntros ([[y b]|[written e]]) "H"; try done; by iApply IH.
  Qed.

  Variable hold : O -> iProp Σ.
  Variable release_step : O -> option E -> W -> W.
  Definition registered (steps : list (progress O)) :=
    ([∗ list] step ∈ steps, match step with
      | Wrote y true => hold y
      | _ => emp
      end)%I.

  (* All cells are lent to each release. Earlier cells have already
     been cleared. Later registered cells still carry their roots. *)
  Theorem run_undo (ds : list D) steps i e v :
    ready ps ds steps i (values v) ->
    drops runtime drop hold release_step -∗ registered steps -∗ memory (Some e) v -∗
    rollback (undo_path None instrumented) ds steps
      (memory (Some e) (replay release_step ds steps e i v)).
  Proof.
    revert steps i v. induction ds as [|d ds IH]; intros [|step steps] i v Hready;
      iIntros "#Hd Hroots Hv"; try done.
    iEval (rewrite /registered big_sepL_cons) in "Hroots".
    iDestruct "Hroots" as "[Hfirst Hrest]".
    destruct step as [|written|y []]; try by iApply (IH _ _ _ Hready with "Hd Hrest Hv").
    destruct Hready as (Hp & Hy & Htail).
    iPoseProof (cleanup runtime ps log drop (operation d.1.1) hold release_step
      d.1.2 i y (Some e) v Hp Hy with "Hd Hfirst Hv") as "H".
    iApply (run_wand (instrumented d.1.1) with "H"). iIntros (status) "[_ Hv]".
    iApply (IH steps (S i) (record release_step d.1.2 y (Some e) i v) Htail
      with "Hd Hrest Hv").
  Qed.
End Converters.
