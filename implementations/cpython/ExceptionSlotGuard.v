From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership CountedGraph.
Require SnakeEyes.Iris.ExceptionSlot.
From SnakeEyes.CAPI Require Import HandleTable.
From SnakeEyes.CPython Require Import ReferenceCounts ExceptionSlotDrop.

Section Guard.
  Context {W : Type} `{Countable Id}.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable f : field.
  Variable outside : Id -> nat.
  Local Notation get := (Iris.ExceptionSlot.value site m f).
  Local Notation graph w := (ContextEdge.heap site (get w)).

  (* Check reachability after installing the new edge. The old field
     may be the sole incoming edge before the store. The exception
     indicator and every remaining caller root count independently. *)
  Definition slot_protected value t rs err :=
    ∀ x, value = Some x -> x ∈ with_indicator rs err ∨
      (0 < external_count (λ _, outside) (graph t) x)%nat.

  Lemma slot_reinstalled w rs err : slot_protected (get w) w rs err.
  Proof.
    intros x Hx. right. rewrite /external_count Hx.
    have Hin : x ∈ graph_incoming (ContextEdge.heap site (Some x)).
    { apply graph_incoming_spec. exists (owner site), (ContextEdge.record site (Some x)).
      split; [apply present|apply target_edge]. }
    rewrite elem_of_multiplicity in Hin. lia.
  Qed.

  Context `{!refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table Id.
  Variable row : W -> iProp Σ.

  Lemma slot_no_final dealloc value t rs err Q :
    slot_protected value t rs err ->
    ⊢ slot_final γ η site m f tab outside row dealloc value t rs err Q.
  Proof.
    intros Hguard. destruct value as [x|]; last done.
    iIntros "(_ & %Hroot & %Hcount & _)". exfalso.
    destruct (Hguard x eq_refl) as [Hin|Hpos]; [contradiction|lia].
  Qed.
End Guard.
