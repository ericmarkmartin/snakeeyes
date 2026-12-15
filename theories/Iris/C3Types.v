From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects C3 ClassOrder C3Types Result TypeInfo TypeSpec.
From SnakeEyes.Iris Require Import Contract TypeInfo TypeSpec.

Section Creation.
  Context {Σ : gFunctors} {W P E H S : Type} `{Countable Id}.
  Variable model : creation_model W Id P E.
  Variable heap : W -> object_heap Id.
  Variable last alignment : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : H -> option Id -> iProp Σ.
  Variable description : S -> declaration P -> iProp Σ.
  Local Notation suffix := (mro_tail (types model)).

  Lemma run_c3_creation how entry h req w bases :
    permitted how req -> admissible model w req ->
    installs_default model heap how req w bases ->
    construction_spec model last alignment runtime argument description how entry -∗
    inputs argument description h req -∗ runtime w None -∗
    run entry h (λ out, inputs argument description h req ∗ ∃ after,
      ⌜create model last alignment how req w out after⌝ ∗
      ⌜match out with
        | Returned cls => usable (types model) after cls ∧ heap_type (types model) after cls = true ∧
            default_order (heap after) (suffix after) cls bases ∧
            c3_tail (suffix w) bases = Some (suffix after cls)
        | Raised _ => True
        end⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hhow Hreq Hdefault) "#Hapi Hin Hw".
    iPoseProof ("Hapi" with "[] Hin Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[$ Hw]". iExists after. iFrame. iSplit; first done.
    iPureIntro. destruct out as [cls|e]; last done. by eapply created_default.
  Qed.

  (* A class rejected for another reason may never reach the MRO
     calculation. This rule predicts failure without naming the error. *)
  Lemma run_c3_conflict how entry h req w bases :
    permitted how req -> admissible model w req ->
    installs_default model heap how req w bases -> c3_tail (suffix w) bases = None ->
    construction_spec model last alignment runtime argument description how entry -∗
    inputs argument description h req -∗ runtime w None -∗
    run entry h (λ out, inputs argument description h req ∗ ∃ e after,
      ⌜out = Raised e⌝ ∗ ⌜create model last alignment how req w out after⌝ ∗
      runtime after (Some e))%I.
  Proof.
    iIntros (Hhow Hreq Hdefault Hconflict) "#Hapi Hin Hw".
    iPoseProof ("Hapi" with "[] Hin Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[$ Hw]".
    destruct (creation_conflict _ _ _ _ _ _ _ _ _ _ Hdefault Hconflict Hstep) as [e ->].
    iExists e, after. by iFrame.
  Qed.
End Creation.

Section Modules.
  Context {Σ : gFunctors} {W P E H V : Type} `{Countable Id}.
  Variable model : type_model W Id P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> Id -> iProp Σ.
  Variable borrow : W -> api_result Id E -> V -> Prop.
  Variable definition_ref : P -> iProp Σ.

  Lemma run_c3_module entry p h w cls bases before b after def m :
    usable model w cls -> heap_type model w cls = true ->
    default_order h (mro_tail model w) cls bases ->
    c3_tail (mro_tail model w) bases = Some (before ++ b :: after) ->
    Forall (λ x, matches model w def x = None) (cls :: before) ->
    matches model w def b = Some m ->
    by_def_spec model runtime receiver borrow definition_ref entry -∗
    receiver p cls -∗ definition_ref def -∗ runtime w None -∗
    run entry (p,def) (λ v, receiver p cls ∗ definition_ref def ∗
      ⌜borrow w (Returned m) v⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hready Hheap Horder Htail Hbefore Hmatch) "#Hapi Hp Hdef Hw".
    have Hfound := c3_inherited_module _ _ _ _ _ _ _ _ _ _ Hheap Horder Htail Hbefore Hmatch.
    iPoseProof ("Hapi" $! (p,def) (cls,def) w with "[] [Hp Hdef] Hw") as "H";
      [done|by iFrame|].
    iApply (run_wand with "H"). iIntros (v) "[($ & _ & $) H]".
    iDestruct "H" as (out final Hcall) "[Hborrow Hw]".
    destruct (module_found _ _ _ _ _ _ _ Hfound Hcall) as [-> ->]. by iFrame.
  Qed.
End Modules.
