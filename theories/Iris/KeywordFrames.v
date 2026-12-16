From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing KeywordFinalizer KeywordFrames.
From SnakeEyes.Iris Require Import Ownership Collection Tracing TracingUpdates MethodGraph
  OperatorPhase CountedGraph.

(* A temporary is the only possible root of the predicate. Other roots
   include the caller's loans, any buffer ticket and the pending error.
   The dictionary edge disappears during truth testing. Retirement is a
   separate step after the integer store and the last temporary release. *)
Section State.
  Context `{!objectsG Σ nat, !ghost_varG Σ (world * option nat * option nat)}.
  Local Existing Instance objects_mapG.
  Variable γ : object_names.
  Variable η : gname.

  Definition retired_if_final w :=
    match stage w with Finalized => retired γ predicate | _ => emp%I end.

  Definition state w err temp :=
    (∃ rs, ⌜predicate ∉ rs⌝ ∗ tracing_state γ (heap w) (with_indicator rs temp) ∗
      ghost_var η 1 (w,err,temp) ∗ accepted_ref (root γ) err ∗
      accepted_ref (root γ) temp ∗ retired_if_final w)%I.
  Definition runtime w err := state w err None.
  Definition held w err x := state w err (Some x).

  Lemma replace_rows how now later rs :
    tracing_state γ (image how now) rs ==∗ tracing_state γ (image how later) rs.
  Proof.
    iIntros "[(%Hclosed & %Hroots & Hmap & Hrs) Hfacts]".
    have Hlookup : records (image how now) !! dictionary = Some (table how now).
    { apply lookup_omap_id_Some. apply table_at. }
    iDestruct (big_sepM_insert_acc _ _ _ _ Hlookup with "Hfacts") as "[Hd Hreplace]".
    iMod (ghost_map_update (Some (table how later)) with "Hmap Hd") as "[Hmap Hd]".
    have Hreplace : <[dictionary := Some (table how later)]> (image how now) = image how later.
    { by rewrite /image insert_insert. }
    iEval (rewrite Hreplace) in "Hmap".
    iModIntro. iSplitL "Hmap Hrs".
    - rewrite /object_store. iFrame. iPureIntro. split; first apply closed_image.
      intros x Hx. rewrite -Hreplace. by apply live_insert, Hroots.
    - rewrite -Hreplace /group_facts /records omap_insert /=.
      iApply ("Hreplace" with "Hd").
  Qed.

  Lemma log_event action w err temp :
    state w err temp ==∗ state (note action w) err temp.
  Proof.
    iIntros "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & He & Ht & Hr)".
    iMod (ghost_var_update (note action w,err,temp) with "Hv") as "Hv".
    iModIntro. iExists rs. by iFrame.
  Qed.

  Lemma pin w x :
    live (heap w) x -> runtime w None ==∗ held w None x.
  Proof.
    iIntros (Hlive) "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & _ & _ & Hr)".
    iMod (traced_root _ _ rs x Hlive with "Hs") as "[Hs Hx]".
    iMod (ghost_var_update (w,None,Some x) with "Hv") as "Hv".
    iModIntro. iExists rs. by iFrame.
  Qed.

  Lemma addition rs x :
    predicate ∉ (rs : gmultiset nat) -> x <> predicate -> predicate ∉ rs ⊎ {[+ x +]}.
  Proof. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. Qed.

  Lemma signal w e :
    live (heap w) e -> e <> predicate -> runtime w None ==∗ runtime w (Some e).
  Proof.
    iIntros (Hlive Hne) "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & _ & _ & Hr)".
    iMod (traced_root _ _ rs e Hlive with "Hs") as "[Hs He]".
    iMod (ghost_var_update (w,Some e,None) with "Hv") as "Hv".
    iModIntro. iExists (rs ⊎ {[+ e +]}). iFrame. iPureIntro. by apply addition.
  Qed.

  Lemma issue w x :
    held w None x ==∗ held w None x ∗ root γ exporter.
  Proof.
    iIntros "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & He & Ht & Hr)".
    iMod (traced_root γ _ (rs ⊎ {[+ x +]}) _ (exporter_live w) with "Hs") as "[Hs $]".
    have Hswap : rs ⊎ {[+ x +]} ⊎ {[+ exporter +]} =
        rs ⊎ {[+ exporter +]} ⊎ {[+ x +]}.
    { apply gmultiset_eq. intros y. rewrite !multiplicity_disj_union. lia. }
    iEval (rewrite Hswap) in "Hs". iModIntro. iExists (rs ⊎ {[+ exporter +]}).
    iFrame. iPureIntro. by apply addition.
  Qed.

  Lemma unpin w err :
    root γ exporter -∗ runtime w err ==∗ runtime w err.
  Proof.
    iIntros "Hx H". iDestruct "H" as (rs Hfree) "([Hs Hfacts] & Hv & He & Ht & Hr)".
    iMod (root_release γ (heap w) rs exporter with "Hs Hx") as "Hs".
    iModIntro. iExists (rs ∖ {[+ exporter +]}). iFrame. iPureIntro.
    rewrite elem_of_multiplicity multiplicity_difference.
    rewrite elem_of_multiplicity in Hfree. lia.
  Qed.

  Lemma detach w :
    stage w = Attached -> held w None predicate ==∗ held (move Detached w) None predicate.
  Proof.
    destruct w as [how current log]. simpl. intros ->.
    iIntros "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & He & Ht & _)".
    iMod (replace_rows how Attached Detached with "Hs") as "Hs".
    iMod (ghost_var_update (move Detached (World how Attached log),None,Some predicate)
      with "Hv") as "Hv".
    iModIntro. iExists rs. by iFrame.
  Qed.

  Lemma finish w err :
    stage w = Detached -> runtime w err ==∗ runtime (move Finalized w) err.
  Proof.
    destruct w as [how current log]. simpl. intros ->.
    iIntros "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & He & Ht & _)".
    iMod (replace_rows how Detached Finalized with "Hs") as "Hs".
    iMod (traced_retire γ _ rs _ _ (before_retirement how) Hfree with "Hs") as "[Hs Hr]".
    { apply closed_after_retirement. exact (closed (World how Finalized log)). }
    iMod (ghost_var_update (move Finalized (World how Detached log),err,None)
      with "Hv") as "Hv".
    iModIntro. iExists rs. by iFrame.
  Qed.

  Lemma discard w err x :
    held w err x ==∗ runtime (remove x err w) err.
  Proof.
    iIntros "H". iDestruct "H" as (rs Hfree) "(Hs & Hv & He & Ht & Hr)".
    iMod (traced_drop γ (heap w) rs x with "Hs Ht") as "Hs".
    iMod (ghost_var_update (w,err,None) with "Hv") as "Hv".
    iAssert (runtime w err) with "[Hs Hv He Hr]" as "Hw"; first by iExists rs; iFrame.
    iMod (log_event (Drop x) w err None with "Hw") as "Hw".
    rewrite /remove. destruct (stage w) eqn:Hstage; try done.
    destruct (Nat.eqb x predicate); last done.
    iMod (finish (note (Drop x) w) err Hstage with "Hw") as "Hw".
    by iApply log_event.
  Qed.
End State.
