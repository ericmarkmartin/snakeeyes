From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage BuilderProfile.
From SnakeEyes.Iris Require Import Contract Ownership Allocation RootList Array SequenceStorage
  GraphHandles GraphRoots BuilderState BuilderSingleton BuilderArray.

Section Example.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Local Notation view := (arrays (builder_model policy)).
  Local Notation class := (payload_class policy).
  Local Notation handle := (graph_handle γ).

  Lemma start_builders h rs q r dl dt bl bt :
    kind dl = ClassBases bl -> kind dt = ClassBases bt ->
    Forall (live h) (reserve_ids policy) ->
    object_store γ h rs -∗ object_fact γ (class ListPayload) q dl -∗
    object_fact γ (class TuplePayload) r dt ==∗
    ∃ η ρ, builder_runtime policy γ η ρ (SequenceWorld h ∅) None.
  Proof.
    iIntros (Hl Ht Hlive) "Hs Hl Ht".
    iDestruct (object_lookup with "Hs Hl") as %Hdl.
    iDestruct (object_lookup with "Hs Ht") as %Hdt.
    iMod (root_acquire _ _ _ _ (ex_intro _ dl Hdl) with "Hs") as "[Hs Hrl]".
    iMod (root_acquire _ _ _ _ (ex_intro _ dt Hdt) with "Hs") as "[Hs Hrt]".
    iMod (acquire_list_roots γ _ _ _ Hlive with "Hs") as "[Hs Hreserve]".
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (ghost_var_alloc (None : option Id)) as (ρ) "Hv".
    iModIntro. iExists η, ρ, _. iFrame "Hs". iSplitL "Hv"; first by iFrame.
    iFrame "Hreserve". iSplitL "Hrl Hl".
    - iFrame "Hrl". iExists q, dl, bl. by iFrame.
    - iFrame "Hrt". iExists r, dt, bt. by iFrame.
  Qed.

  Context `{!Infinite Id}.
  Variable η ρ : gname.
  Local Notation state := (builder_runtime policy γ η ρ).

  (* Make a one-item container, then retain its first element. The
     original and newly acquired handles coexist, including on a tuple
     where the read operation is shared with the bare graph. *)
  Lemma make_and_read family y w :
    (1 <= payload_limit policy family)%Z -> root γ y -∗ state w None ==∗
    ∃ after, ⌜contents view family after (fresh_sequence w) = Some [y]⌝ ∗
      state after None ∗ root γ (fresh_sequence w) ∗ root γ y ∗ root γ y.
  Proof.
    iIntros (Hbound) "Hy Hw".
    iPoseProof (run_builder_one_fresh policy γ η ρ family y w Hbound with "[Hy] Hw") as "H";
      first by iFrame.
    iMod (realize_builder_one policy γ η ρ family y _ with "H")
      as (v) "(_ & [_ Hy] & Hx & H)".
    iDestruct "H" as (after Hxs) "Hw".
    iPoseProof (builder_read_spec policy γ η ρ family) as "#Hget".
    iPoseProof (run_hit view state handle handle (@eq Z) (@eq (option Id))
      (λ w, live (sequence_heap w)) (λ _ : sequence_world Id, @id Id) family true
      (builder_read policy γ η ρ family) (fresh_sequence w) 0 [y] (fresh_sequence w) after
      0 y eq_refl Hxs eq_refl with "Hget Hx Hw") as "H".
    iMod (realize_builder_read policy γ η ρ family (fresh_sequence w,0%Z) _
      with "H") as (r) "([_ Hx] & [_ Hr] & Hw)".
    iDestruct "Hr" as (p) "[_ [_ Hnew]]". iModIntro. iExists after. by iFrame.
  Qed.
End Example.

(* One actual reserve object suffices for this example. The six
   independent cache references to it exercise alias accounting. *)
Definition small_budget := BuilderProfile
  (λ family, match family with ListPayload => 1 | TuplePayload => 2 end)
  (λ _, 2%Z) (λ _, 4) (λ _, 4).

Example build_and_promote `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
    !ghost_varG Σ (option nat)} family :
  ⊢ |==> ∃ γ η ρ w x,
    builder_runtime small_budget γ η ρ w None ∗ root γ x ∗ root γ 3 ∗ root γ 3 ∗
    ⌜contents (arrays (builder_model small_budget)) family w x = Some [3]⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hmeta]".
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta.
  iMod (allocate_initialized _ _ _ 1 0 (ClassBases []) with "Hs") as "[Hs Hl]".
  { done. }
  { exact Hmeta. }
  { intros y. by rewrite elem_of_nil. }
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta1.
  iMod (allocate_initialized _ _ _ 2 0 (ClassBases []) with "Hs") as "[Hs Ht]".
  { done. }
  { exact Hmeta1. }
  { intros y. by rewrite elem_of_nil. }
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta2.
  iMod (allocate_initialized _ _ _ 3 0 Ordinary with "Hs") as "[Hs Hitem]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta3.
  iMod (allocate_initialized _ _ _ 4 0 Ordinary with "Hs") as "[Hs He]"; [done|done|done|].
  iDestruct (object_lookup with "Hs Hitem") as %Hy.
  iDestruct (object_lookup with "Hs He") as %He.
  iMod (root_acquire _ _ _ _ (ex_intro _ _ Hy) with "Hs") as "[Hs Hy]".
  iMod (start_builders small_budget γ _ _ _ _
    (initial_record 0 (ClassBases [])) (initial_record 0 (ClassBases [])) [] [] eq_refl eq_refl with "Hs Hl Ht")
    as (η ρ) "Hw".
  { apply Forall_forall. intros y Hy'. have H4 : y = 4.
    { simpl in Hy'. rewrite !elem_of_cons elem_of_nil in Hy'. tauto. }
    subst y. by eexists. }
  iMod (make_and_read small_budget γ η ρ family 3 _ with "Hy Hw")
    as (after) "(%Hxs & Hw & Hx & Hy & Hnew)"; first done.
  iModIntro. iExists γ, η, ρ, after, _. iFrame "Hw Hx Hy Hnew". done.
Qed.
