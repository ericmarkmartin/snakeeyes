From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Collections Sequence SequenceStorage
  HintExample ArrayDrainExample GraphCollection GraphFast KeyedTemporary.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ObjectCall GraphHandles
  Reference GraphCopy GraphCollectionDrop GraphFast Sequence RealizeTemporary.

Section Fast.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable empty : option Id.
  Variable f : ArrayDrainExample.failure.
  Variable n : Length.length_value maximum.
  Variable refusal : Id -> obj.
  Variable matches : Id -> bool.
  Variable detail : list Z -> Id -> obj.
  Local Notation state := (queue_state Id).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation active := (GraphCopy.runtime cfg γ η δ ζ empty).
  Variable base : collection_model state Id Id.
  Variable ops : sequence_ops state Id Id.
  Local Notation profile := (GraphFast.model cfg empty f n refusal matches detail base ops).
  Local Notation result_of := (Runtime.GraphFast.execute cfg empty f n refusal matches detail base ops).
  Implicit Types (w : state) (rs : gmultiset Id) (x y : Id) (msg : list Z).

  Local Notation make := (GraphFast.raw cfg γ η δ ζ empty f n refusal matches detail base ops).
  Local Notation same := (@eq (option Id)).
  Local Notation inert := (λ (_ : Id) (_ : option Id) (before after : state), after = before).

  Lemma drop_contract : ⊢ release_spec active same loan inert (graph_drop γ).
  Proof.
    iIntros "!>" (v obj w err) "Hv [%Hcache Hw]".
    iDestruct (reference_exact with "Hv") as "[-> Hv]".
    destruct obj as [x|]; last by iExists w; iFrame.
    iDestruct "Hw" as (rs) "[Hw Hr]".
    iPoseProof (GraphCollectionDrop.drop cfg γ η δ ζ w rs err x with "Hw Hv") as "H".
    iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "Hw". iExists w.
    iSplit; first done. iSplit; first done. iExists _. by iFrame.
  Qed.

  (* Execute the same two owned calls and release as the generated
     client. The surviving result root may alias the first one. *)
  Lemma execute_twice x msg w :
    let reply := result_of x msg w in
    hold x -∗ active w None ==∗
    hold x ∗ success_refs hold reply.1 ∗ active reply.2 (pending reply.1).
  Proof.
    intros reply. iIntros "Hx Hw".
    iPoseProof (GraphFast.implementation cfg γ η δ ζ empty f n refusal matches detail base ops)
      as "#Hapi".
    iMod (execute_keyed active loan loan loan message same (λ _, True%I) any any
      (fast profile) (fast profile) inert make make (graph_drop γ) x msg x msg w
      (GraphFast.realize_raw cfg γ η δ ζ empty f n refusal matches detail base ops)
      (GraphFast.realize_raw cfg γ η δ ζ empty f n refusal matches detail base ops)
      (realize_drop γ) I ltac:(by intros)
      with "Hapi Hapi [] [] [Hx] [//] Hw") as (v) "(Hx & _ & H)".
    - iApply drop_contract.
    - iIntros "!>" (h o) "Hv". iFrame. by iIntros "?".
    - by iFrame.
    - iDestruct "H" as (out after Hstep) "H".
      apply (fast_inert profile inert x msg w out after ltac:(by intros)) in Hstep.
      apply (GraphFast.computed cfg empty f n refusal matches detail base ops x msg w)
        in Hstep as [-> ->].
      iDestruct "Hx" as "[_ $]". iModIntro.
      rewrite -result_reference_equiv. iDestruct "H" as "[Hr $]".
      subst reply. destruct (result_of x msg w).1; last done. by iDestruct "Hr" as (h _) "[_ $]".
  Qed.
End Fast.
