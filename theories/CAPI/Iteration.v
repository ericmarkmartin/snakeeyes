From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration.
From SnakeEyes.Iris Require Import Contract Iteration.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall.

Section Iteration.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable lookup : iteration_kind -> World -> Object -> option Slot.
  Variable invoke : iteration_kind -> iter_route Slot -> Object -> World ->
    api_result Object Exception -> World -> Prop.

  Definition get_iter_post kind p o w v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜get_iter_call capabilities lookup invoke kind o w out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition get_iter_spec kind (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
       WP call_ptr f p {{ get_iter_post kind p o w }})%I.

  Theorem get_iter_spec_equiv kind api :
    get_iter_spec kind api ⊣⊢ generic_get_iter_spec runtime receiver capabilities lookup invoke kind
      (object_binding owned_ref (call_ptr api)).
  Proof. apply object_call_equiv. Qed.

  (* SelfIter returns the receiver itself with an additional strong reference. *)
  Definition self_iter_spec (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
       WP call_ptr f p {{ v, ⌜val_to_loc v = Some p /\ p.2 <> 0⌝ ∗
         receiver p o ∗ owned_ref p o ∗ runtime w None }})%I.

  Theorem self_iter_spec_equiv api :
    self_iter_spec api ⊣⊢ generic_self_iter_spec runtime receiver owned_ref pointer_value
      (projected_binding (call_ptr api) id).
  Proof. done. Qed.

  Variable advance : Object -> World -> api_result (option Object) Exception -> World -> Prop.
  Variable is_stop : Exception -> bool.
  Variable release_stop : Exception -> World -> World -> Prop.

  Definition next_post p o w v : iProp Σ :=
    (receiver p o ∗ ∃ item err after,
      ⌜next_call advance is_stop release_stop o w item err after⌝ ∗
      optional_ref owned_ref item v ∗ runtime after err)%I.

  Definition next_spec (f : loc) : iProp Σ :=
    (□ ∀ p o w, ⌜supports CheckIterator (capabilities w o) = true⌝ -∗
       receiver p o -∗ runtime w None -∗ WP call_ptr f p {{ next_post p o w }})%I.

  Lemma next_post_equiv p o w v :
    next_post p o w v ⊣⊢ generic_next_post runtime receiver owned_ref pointer_value
      advance is_stop release_stop p o w v.
  Proof.
    rewrite next_outcome_equiv. iSplit; iIntros "[$ Hpost]";
      iDestruct "Hpost" as (item err after Hnext) "[Href Hw]";
      iExists item, err, after; destruct item; by iFrame.
  Qed.

  Theorem next_spec_equiv api :
    next_spec api ⊣⊢ generic_next_spec runtime receiver owned_ref pointer_value capabilities
      advance is_stop release_stop (projected_binding (call_ptr api) id).
  Proof.
    iSplit; iIntros "#Hapi !>" (p x w Hiter) "Hp Hw";
      iPoseProof ("Hapi" with "[//] Hp Hw") as "Hcall";
      iApply (wp_wand with "Hcall"); iIntros (v) "Hpost".
    - by rewrite -next_post_equiv.
    - by rewrite next_post_equiv.
  Qed.

  (* The same NULL value indicates exhaustion and an unsuppressed error.
     Only StopIteration is released here, potentially changing the world. *)
  Lemma wp_next_raised api p x w e mid :
    supports CheckIterator (capabilities w x) = true ->
    (forall out final, advance x w out final -> out = Raised e /\ final = mid) ->
    next_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      if is_stop e then ∃ after, ⌜release_stop e mid after⌝ ∗ runtime after None
      else runtime mid (Some e) }}.
  Proof.
    iIntros (Hiter Hknown) "Hapi Hp Hw". iEval (rewrite next_spec_equiv) in "Hapi".
    iApply (run_next_raised runtime receiver owned_ref pointer_value capabilities
      advance is_stop release_stop (projected_binding (call_ptr api) id)
      p x w e mid Hiter Hknown with "Hapi Hp Hw").
  Qed.

  Lemma wp_next_return api p x w value final :
    supports CheckIterator (capabilities w x) = true ->
    (forall out mid, advance x w out mid -> out = Returned value /\ mid = final) ->
    next_spec api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ optional_ref owned_ref value v ∗ runtime final None }}.
  Proof.
    iIntros (Hiter Hknown) "Hapi Hp Hw". iEval (rewrite next_spec_equiv) in "Hapi".
    iPoseProof (run_next_return runtime receiver owned_ref pointer_value capabilities
      advance is_stop release_stop (projected_binding (call_ptr api) id)
      p x w value final Hiter Hknown with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & Href & $)".
    by rewrite optional_ref_equiv.
  Qed.
End Iteration.
