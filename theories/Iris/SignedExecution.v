From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed SequenceStorage
  GraphCollection GraphIndex GraphSigned.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods OperatorPhase Realization
  GraphList GraphListRelease GraphSigned.

(* Run a terminating callback profile in the logical store. Results
   stay rooted until the caller gives them back. *)
Section Execution.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Variable base : sequence_model (queue_state Id) Id Id m.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable custom : callbacks Σ Id m.
  Local Notation state := (queue_state Id).
  Local Notation hold := (root γ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation model := (GraphSigned.model cfg reserve m base).

  Lemma get w x i answer next :
    reads_terminate m custom ->
    effect_at (λ before, sequence_read model x before i) w answer next ->
    read_spec cfg m base γ η δ ζ custom -∗ hold x -∗ active w None ==∗
    hold x ∗ success_refs hold answer ∗ active next (pending answer).
  Proof.
    iIntros (Htotal Hanswer) "Hcustom Hx Hw".
    iPoseProof (read_contract cfg reserve m base γ η δ ζ custom with "Hcustom") as "#Hget".
    iPoseProof ("Hget" $! x i w with "Hx [] Hw") as "H"; first done.
    iMod (realize_worker cfg reserve m base γ η δ ζ custom Htotal (x,i) _ with "H")
      as (out after Hstep) "[(Hx & _ & Hr) Hw]".
    destruct (proj1 (Hanswer out after) Hstep) as [-> ->]. by iFrame.
  Qed.

  Variable drop : binding Σ Id unit.
  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Lemma change w x i v answer next :
    writes_terminate m custom -> realizable drop ->
    effect_at (λ before, sequence_write model v x before i) w answer next ->
    write_spec cfg m base γ η δ ζ custom -∗ drops cfg γ η δ ζ R drop -∗
    hold x -∗ accepted_ref hold v -∗ active w None ==∗
    hold x ∗ accepted_ref hold v ∗ active next (pending answer).
  Proof.
    iIntros (Htotal Hdrop Hanswer) "Hcustom Hd Hx Hv Hw".
    iPoseProof (write_contract cfg reserve m base γ η δ ζ custom drop R
      with "Hcustom Hd") as "#Hwrite".
    iPoseProof ("Hwrite" $! (x,v) i w with "[Hx Hv] [] Hw") as "H"; [by iFrame|done|].
    iMod (realize_update cfg reserve m base γ η δ ζ custom drop Htotal Hdrop (x,v,i) _ with "H")
      as (out after Hstep) "[([Hx Hv] & _) Hw]".
    destruct (proj1 (Hanswer out after) Hstep) as [-> ->]. by iFrame.
  Qed.
End Execution.
