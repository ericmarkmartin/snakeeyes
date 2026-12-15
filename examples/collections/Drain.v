From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length Indexed Collections LengthHint
  SequenceIterator ArrayDrain ArrayWorker.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O M C D E : Type} {maximum : Z}.
  Local Notation len := (length_value maximum).
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : hint_protocol W O E maximum.
  Variable defaults : array_kind -> len.
  Variable allocate : effect W O E.
  Variable lists : O -> array_worker W O M len C unit E.
  Variable tuples : array_worker W O unit len D O E.
  Local Notation m := (protocol get capture hint defaults allocate lists tuples).
  Variable base : collection_model W O E.
  Variable use : W -> O -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation profile := (SequenceIterator.model m base use).
  Local Notation emitted := (yielded get capture hint defaults allocate lists tuples).
  Variable list_items : O -> C -> list O.
  Variable tuple_items : D -> list O.
  Definition contains kind w dst xs := contents (arrays base) kind w dst = Some xs.

  Definition conversion_result kind src w (out : api_result O E) after :=
    match out with
    | Returned dst => exact_array base kind after dst = true /\
        exists xs, emitted kind src w dst after xs /\ contains kind after dst xs
    | Raised e => collect_iterator m kind src w (Raised e) after
    end.

  (* A successful result contains exactly the yielded occurrences in
     order, including aliases. The initial estimate need not be exact. *)
  Lemma wp_yielded kind client api q src w :
    storage_laws hint lists tuples contains list_items tuple_items ->
    routed base use kind w src ->
    fntbl_entry client (collect_client (sequence_op kind) api) -∗
    collect_spec profile runtime receiver owned (sequence_op kind) api -∗
    receiver q src -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q src ∗ ∃ out after,
      ⌜conversion_result kind src w out after⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hlaws Hroute) "Hfn Hapi Hq Hw".
    have Hallowed : allowed profile (sequence_op kind) w src by destruct kind.
    iPoseProof (wp_collect_client profile runtime receiver owned (sequence_op kind)
      client api q src w Hallowed with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H". iExists out,after. iFrame.
    iPureIntro. apply (selected m base use _ _ _ _ _ Hroute) in Hstep as [Hrun Hshape].
    destruct out as [dst|e]; last exact Hrun. split; first exact Hshape.
    exact (contents_of get capture hint defaults allocate lists tuples contains
      list_items tuple_items kind src w dst after Hlaws Hrun).
  Qed.
End Clients.
