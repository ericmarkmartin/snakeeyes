From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI ThreadData.
Require SnakeEyes.Runtime.FrameScopes.
From SnakeEyes.Iris Require Import Contract ThreadAPI ThreadData.
From SnakeEyes.CAPI Require Import Unary Reference Binding ThreadAPI.

Section Data.
  Context {W I A O E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable owned : loc -> O -> iProp Σ.
  Variable handles : state_handles T I.
  Variable dicts : state_dicts W T I O E.
  Variable frames : T -> FrameScopes.scopes W A O E.
  Implicit Types (f : loc) (t : T) (i : I).

  Definition thread_dict_api f : iProp Σ :=
    thread_dict_spec model worker runtime pointer_value live address dicts
      (projected_binding (λ _ : unit, Call (Val f) []) id).

  Definition interpreter_dict_api f : iProp Σ :=
    interpreter_dict_spec model worker runtime pointer_value live address dicts
      (projected_binding (λ i, call_ptr f (interpreter_address handles i)) id).

  Definition thread_frame_api f : iProp Σ :=
    thread_frame_spec model worker runtime pointer_value owned frames
      (projected_binding (λ t, call_ptr f (thread_address handles t)) id).

  Definition current_frame t i w :=
    frame_post model worker runtime pointer_value owned frames t t i w.

  Lemma frame_calls get read t i w :
    attached_thread model worker t i w ->
    thread_api model worker (λ w, runtime w None) handles get -∗
    thread_frame_api read -∗ runtime w None -∗
    WP Call (Val get) [] {{ p, ⌜thread_result handles (Some t) p⌝ ∗
       WP call_ptr read (thread_address handles t) {{ current_frame t i w }} }}.
  Proof.
    exact (read_current_frame model worker runtime pointer_value owned frames (thread_result handles)
      (projected_binding (λ _ : unit, Call (Val get) []) id)
      (projected_binding (λ t, call_ptr read (thread_address handles t)) id) t i w).
  Qed.

  Definition kept_dict t i w v : iProp Σ :=
    (∃ out after, ⌜get_dict dicts (ThreadSlot t) w out after⌝ ∗
      ⌜attached_thread model worker t i after⌝ ∗ optional_ref owned out v ∗ runtime after None)%I.

  Lemma keep_calls get keep t i w :
    attached_thread model worker t i w ->
    thread_dict_api get -∗ xnewref_spec runtime owned live address keep -∗ runtime w None -∗
    WP Call (Val get) [] {{ p, WP Call (Val keep) [Val p] {{ kept_dict t i w }} }}.
  Proof.
    iIntros (Hcurrent) "[#Hget _] #Hkeep Hw".
    iApply (wp_wand with "(Hget [//] Hw)"). iIntros (p) "H".
    iDestruct "H" as (out after Hdict) "(%Hafter & %Hp & Hw)".
    iPoseProof ("Hkeep" $! p out after None with "[] Hw") as "H".
    { iPureIntro. by apply borrowed_equiv. }
    iApply (wp_wand with "H"). iIntros (v) "(_ & Href & Hw)". iExists out, after. by iFrame.
  Qed.

  Lemma keep_existing t i w obj v :
    stored dicts w (ThreadSlot t) = Some obj ->
    kept_dict t i w v -∗ optional_ref owned (Some obj) v ∗ runtime w None.
  Proof.
    iIntros (Hstored) "H". iDestruct "H" as (out after Hread) "(_ & Href & Hw)".
    destruct (get_existing _ _ _ _ _ _ Hstored Hread) as [-> ->]. by iFrame.
  Qed.
End Data.
