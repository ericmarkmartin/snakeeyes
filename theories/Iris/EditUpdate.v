From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GraphEdit.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization GraphTransition
  GraphEdit.

Section Update.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable η : gname.
  Local Notation current := (edit_state γ heap η).
  Local Notation owned := (accepted_ref (root γ)).

  (* A direct update form of the existing binding. It can be paired
     with a second authority, e.g. the outstanding buffer exports. *)
  Lemma edit_update w err after final consume issue :
    graph_edit (heap w) (heap after) -> available (heap after) final ->
    available (heap after) issue ->
    current w err -∗ owned consume ==∗ current after final ∗ owned issue.
  Proof.
    iIntros (Hg He Hi) "Hw Hx".
    pose (action := λ (_ : unit) (_ : W) (_ : option Id), (tt,after,final)).
    iMod (realize_edit γ heap η action (λ _, consume) (λ _, issue) tt
      (λ _, current after final ∗ owned issue)%I with "[Hw Hx]") as (_) "H"; last done.
    iApply (run_edit γ heap η action _ _ tt w err _ Hg He Hi with "Hw Hx").
    by iIntros "$ $".
  Qed.

  Lemma edit_consuming w err after x :
    graph_edit (heap w) (heap after) ->
    current w err -∗ root γ x ==∗ current after err.
  Proof.
    iIntros (Hg) "Hw Hx".
    iDestruct (edit_pending with "Hw") as %He.
    have Hfinal : available (heap after) err.
    { destruct err as [e|]; last done. exact (edit_live _ _ Hg e He). }
    iMod (edit_update w err after err (Some x) None Hg Hfinal I with "Hw Hx") as "[$ _]".
    done.
  Qed.
End Update.
