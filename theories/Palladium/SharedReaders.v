From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing Refinement Framing
  Sequences Length Shares Items Projection ReturnObject ReturnTyping ReturnCalls
  FrameTyping FramedReturn.

(* Two sequential clients have separate read fractions. The callee can
   pass the object on or propagate an exception. On handoff the caller
   gets its own fraction and the callee's fraction stays framed. Every
   exit restores their sum. The slot table is deliberately unrestricted. *)
Section Sharing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Local Notation world := (sequence_state Id).
  Local Notation env := (environment Σ world Id).
  Local Notation row q := (published γ η x q header family items).
  Implicit Types (p q : Qp) (w : world).

  Definition reader q : env := [(x,share γ η q header family items None)].
  Definition readers p q := with_resource (row q) (reader p).

  Lemma reader_evidence q w : evidence (reader q) w ⊣⊢ row q.
  Proof.
    rewrite /evidence /reader big_sepL_singleton /= /share /slot_evidence.
    by iSplit; [iIntros "[$ _]"|iIntros "$"].
  Qed.

  Lemma readers_evidence p q w : evidence (readers p q) w ⊣⊢ row (p+q).
  Proof.
    rewrite /readers resource_evidence; last done. rewrite reader_evidence.
    by rewrite (fractional_split _ _ p q (published_as_fractional γ η x _ header family items)).
  Qed.

  Lemma reader_loan q : row_loan γ η (reader q) x q header family items.
  Proof. apply (local_loan _ _ _ 0 _ _ _ _ _ None). done. Qed.

  Context {Slot F : Type} `{!ghost_varG Σ (machine_state world Id),
    !ghost_varG Σ (machine_state (result_world world Id) Id)}.
  Variable m : runtime_model world Id Slot F.
  Variable fault : Id.
  Variable δ ε : gname.
  Local Notation aux := (sequence_extra fault γ η).

  Definition read_post {A} q (P : world -> A -> Prop) w (r : A) : iProp Σ :=
    (⌜P w r⌝ ∗ row q)%I.

  Theorem share_readers p q body next (P : world -> api_result Id Id -> Prop)
      (Q : world -> outcome Id -> Prop) :
    object_typed m γ δ objects aux (reader p) [] body (read_post p P) ->
    (∀ w y, P w (Returned y) ->
      y = x ∧ typed m γ ε objects aux (reader q) next (read_post q Q)) ->
    (∀ w e, P w (Raised e) -> Q w (Raised e)) ->
    linked_typed m γ δ ε objects aux (readers p q) body next (read_post (p+q) Q).
  Proof.
    intros Hbody Hnext Herr.
    eapply (call_with_resource _ _ _ _ _ (row q) ε); [done|exact Hbody| |].
    - iIntros (w y) "Hw [%Hresult Hp] Hq".
      destruct (Hnext w y Hresult) as [-> Htyped].
      iExists (readers q p). iSplit; first done. iSplit.
      + iPureIntro. eapply typed_consequence.
        * exact (typed_frame _ _ _ _ _ (row p) _ _ _ _ Htyped ltac:(done)).
        * apply entails_refl.
        * iIntros (after out) "[[%HQ Hq] Hp]". iSplit; first done.
          by iCombine "Hp Hq" as "H".
      + iFrame "Hw". rewrite readers_evidence. by iCombine "Hq Hp" as "H".
    - iIntros (w e) "[%Herror Hp] Hq". iSplit; first by iPureIntro; apply Herr.
      by iCombine "Hp Hq" as "H".
  Qed.
End Sharing.
