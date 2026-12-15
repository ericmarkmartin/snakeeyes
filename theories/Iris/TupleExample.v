From Stdlib Require Import ZArith.
From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed TupleView GraphTuple.
From SnakeEyes.Iris Require Import Contract Ownership Allocation GraphHandles GraphIndicator
  GraphRoots GraphTuple TupleProtocol TupleRoots Realization.

Section TwoReads.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable m : Z.
  Variable exc : Id.
  Local Notation slot := (error_slot γ η).
  Local Notation get := (tuple_get γ η m exc).

  (* Try direct -1, observe and clear the error, acquire both entries
     through the sequence protocol, then release the original tuple.
     The four return values remain observable to the caller. *)
  Definition two_reads : binding Σ Id (option Id * option Id * option Id * option Id).
  Proof.
    refine {| run := λ x Φ,
      run (tuple_acquire γ η exc) (x,(-1)%Z) (λ miss,
      run (graph_occurred γ η) tt (λ tag,
      run (graph_clear γ η) tt (λ _,
      run get (x,(-1)%Z) (λ last,
      run get (x,(-2)%Z) (λ first,
      run (graph_drop γ) (Some x) (λ _, Φ (miss,tag,last,first))))))) |}.
    iIntros (x Φ Ψ) "H Hk". do 6 (iApply (run_wand with "H"); iIntros (?) "H").
    by iApply "Hk".
  Defined.

  Lemma realize_two_reads : realizable two_reads.
  Proof.
    iIntros (x Φ) "H".
    iMod (realize_tuple_acquire γ η exc (x,(-1)%Z) _ with "H") as (miss) "H".
    iMod (realize_occurred γ η tt _ with "H") as (tag) "H".
    iMod (realize_clear γ η tt _ with "H") as (_) "H".
    iMod (realize_tuple_get γ η m exc (x,(-1)%Z) _ with "H") as (last) "H".
    iMod (realize_tuple_get γ η m exc (x,(-2)%Z) _ with "H") as (first) "H".
    iMod (realize_drop γ (Some x) _ with "H") as (_) "H". by iExists (miss,tag,last,first).
  Qed.

  Lemma run_two_reads h rs x y cls d :
    exact_tuple m cls h x [y;y] -> object_at h exc d ->
    object_store γ h (rs ⊎ {[+ x +]}) -∗ slot None -∗ root γ x -∗
    run two_reads x (λ result, ⌜result = (None,Some (class_id d),Some y,Some y)⌝ ∗
      object_store γ h (rs ⊎ {[+ y +]} ⊎ {[+ y +]}) ∗ slot None ∗ root γ y ∗ root γ y)%I.
  Proof.
    iIntros (Htuple Hd) "Hs He Hx".
    iPoseProof (recover_tuple_miss γ η exc _ _ x [y;y] (-1) d
      (proj1 Htuple) eq_refl Hd with "Hs He") as "H".
    iApply (run_wand with "H"). iIntros (miss) "[-> H]".
    iApply (run_wand with "H"). iIntros (tag) "[-> H]".
    iApply (run_wand with "H"). iIntros (_) "[Hs He]".
    iApply (sequence_hit_roots γ η exc m cls h _ x [y;y] (-1) y _ Htuple eq_refl with "Hs He").
    iIntros "Hs He Hlast".
    iApply (sequence_hit_roots γ η exc m cls h _ x [y;y] (-2) y _ Htuple eq_refl with "Hs He").
    iIntros "Hs He Hfirst". iApply (run_drop with "Hs Hx"). iIntros "Hs".
    have Hrs : (rs ⊎ {[+ x +]} ⊎ {[+ y +]} ⊎ {[+ y +]}) ∖ {[+ x +]} =
      rs ⊎ {[+ y +]} ⊎ {[+ y +]}.
    { apply gmultiset_eq. intros z. rewrite multiplicity_difference !multiplicity_disj_union. lia. }
    iEval (rewrite Hrs) in "Hs". by iFrame.
  Qed.
End TwoReads.

(* Build a closed graph from scratch. 0 is the metaclass, 1 the
   tuple class, 2 the exception class, 3 a shared value, 4 a reserved
   exception, and 5 the tuple. The last update retires just the tuple. *)
Example release_tuple_keep_aliases `{!objectsG Σ nat, !ghost_varG Σ (option nat)} :
  ⊢ |==> ∃ γ η (h : object_heap nat),
    object_store γ h ({[+ 4 +]} ⊎ {[+ 3 +]} ⊎ {[+ 3 +]}) ∗ error_slot γ η None ∗
    retired γ 5 ∗ root γ 4 ∗ root γ 3 ∗ root γ 3 ∗ ⌜live h 3⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hmeta]".
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta.
  iMod (allocate_initialized _ _ _ 1 0 (ClassBases []) with "Hs") as "[Hs Hcls]".
  { done. }
  { exact Hmeta. }
  { intros y. by rewrite elem_of_nil. }
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta1.
  iMod (allocate_initialized _ _ _ 2 0 (ClassBases []) with "Hs") as "[Hs Herror]".
  { done. }
  { exact Hmeta1. }
  { intros y. by rewrite elem_of_nil. }
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta2.
  iMod (allocate_initialized _ _ _ 3 0 Ordinary with "Hs") as "[Hs Hitem]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Herror") as %Herror.
  iMod (allocate_initialized _ _ _ 4 2 Ordinary with "Hs") as "[Hs Hexc]"; [done|done|done|].
  iDestruct (initial_class_fact with "Hs Hcls") as %Hcls.
  iDestruct (object_lookup with "Hs Hitem") as %Hitem.
  iDestruct (store_closed with "Hs") as %Hclosed.
  iMod (allocate_initialized _ _ _ 5 1 (TupleItems [3;3]) with "Hs") as "[Hs Htuple]".
  { done. }
  { exact Hcls. }
  { intros y. rewrite !elem_of_cons elem_of_nil. intros [->|[->|[]]]; by eexists. }
  iDestruct (object_lookup with "Hs Htuple") as %Htuple.
  iDestruct (object_lookup with "Hs Hexc") as %Hexc.
  iMod (root_acquire _ _ _ 4 (ex_intro _ _ Hexc) with "Hs") as "[Hs Hr]".
  iMod (root_acquire _ _ _ 5 (ex_intro _ _ Htuple) with "Hs") as "[Hs Hx]".
  iMod (ghost_var_alloc (None : option nat)) as (η) "He".
  iPoseProof (run_two_reads γ η 2 4 _ _ 5 3 1 _
    (exact_tuple_record 2 1 _ 5 _ [3;3] Htuple eq_refl eq_refl (ltac:(done))) Hexc
    with "Hs [He] Hx") as "H".
  { by iFrame. }
  iMod (realize_two_reads γ η 2 4 5 _ with "H") as (result) "H".
  iDestruct "H" as "(%Hresult & Hs & He & Hfirst & Hlast)".
  iEval (rewrite left_id_L) in "Hs".
  iMod (object_retire with "Hs Htuple") as "[Hs Hdead]".
  { rewrite !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. intros [[H|H]|H]; discriminate. }
  { by apply fresh_no_incoming. }
  iDestruct (root_live with "Hs Hfirst") as %Hlive.
  iModIntro. iExists γ, η, _. by iFrame.
Qed.
