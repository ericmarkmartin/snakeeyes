From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing SequenceStorage DictStorage.
From SnakeEyes.Iris Require Import Ownership Collection GraphBootstrap GraphRoots RootList
  SequenceStorage DictStorage DictionaryState.

(* Import a checked dictionary snapshot. The designated receiver is
   writable. Other objects contribute their edges to heap closure and
   may be read through the store. Roots are per occurrence. *)
Section Bootstrap.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Local Notation state := (dictionary_world Id).
  Implicit Types (w : state) (x exc : Id) (pins : list Id).

  Lemma bootstrap_counted w x header xs pins :
    heap_closed (heap w) -> consistent (sequence_part w) -> dict_consistent w ->
    dictionaries w !! x = Some (header,xs) -> items_live (sequence_part w) pins ->
    ⊢ |==> ∃ γ η κ,
      dictionary_store γ η κ w (list_to_set_disj pins) ∗ dictionary_fact γ κ x 1 header xs ∗
      [∗ list] y ∈ pins, root γ y.
  Proof.
    iIntros (Hclosed Hseq Hdict Hx Hlive).
    iMod (bootstrap_graph _ ∅ Hclosed) as (γ) "([Hs Hfacts] & _ & _)".
    { intros y Hy. by rewrite gmultiset_elem_of_empty in Hy. }
    have Hrow : records (heap w) !! x = Some (dict_record header xs).
    { destruct (Hdict x header xs Hx) as [_ Hobj].
      by rewrite /records lookup_omap /heap Hobj. }
    iDestruct (big_sepM_lookup _ _ _ _ Hrow with "Hfacts") as "Hx".
    iMod (ghost_map_alloc (payloads (sequence_part w))) as (η) "[Hp _]".
    iMod (ghost_map_alloc (dictionaries w)) as (κ) "[Hm Hrows]".
    iDestruct (big_sepM_lookup _ _ _ _ Hx with "Hrows") as "Hd".
    iMod (acquire_list_roots γ _ ∅ pins with "Hs") as "[Hs Hpins]".
    { by apply Forall_forall. }
    iEval (rewrite left_id_L) in "Hs".
    iModIntro. iExists γ,η,κ. rewrite /dictionary_fact /dictionary_store /sequence_store.
    by iFrame.
  Qed.

  Lemma bootstrap_store w x header xs pins :
    heap_closed (heap w) -> consistent (sequence_part w) -> dict_consistent w ->
    dictionaries w !! x = Some (header,xs) -> items_live (sequence_part w) pins ->
    ⊢ |==> ∃ γ η κ rs,
      dictionary_store γ η κ w rs ∗ dictionary_fact γ κ x 1 header xs ∗
      [∗ list] y ∈ pins, root γ y.
  Proof.
    iIntros (Hclosed Hseq Hdict Hx Hlive).
    iMod (bootstrap_counted w x header xs pins Hclosed Hseq Hdict Hx Hlive)
      as (γ η κ) "H". iModIntro. by iExists γ,η,κ,(list_to_set_disj pins).
  Qed.

  Context `{!ghost_varG Σ (option Id)}.

  Lemma bootstrap_runtime w x exc header xs pins :
    heap_closed (heap w) -> consistent (sequence_part w) -> dict_consistent w ->
    dictionaries w !! x = Some (header,xs) -> items_live (sequence_part w) (exc :: pins) ->
    ⊢ |==> ∃ γ η κ δ,
      dictionary_runtime γ η κ δ x exc w None ∗ [∗ list] y ∈ pins, root γ y.
  Proof.
    iIntros (Hclosed Hseq Hdict Hx Hlive).
    iMod (bootstrap_store w x header xs _ Hclosed Hseq Hdict Hx Hlive)
      as (γ η κ rs) "(Hs & Hd & He & Hpins)".
    iMod (ghost_var_alloc (None : option Id)) as (δ) "Hv".
    iModIntro. iExists γ,η,κ,δ. iSplitR "Hpins"; last done.
    rewrite state_storage. iExists rs,header,xs. rewrite /error_slot. by iFrame.
  Qed.
End Bootstrap.
