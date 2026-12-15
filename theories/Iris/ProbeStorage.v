From Stdlib Require Import ZArith Lia.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects SequenceStorage DictWalk DictStorage
  Mutation HashProbe TableLookup ProbeStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage DictStorage.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Implicit Types (γ : object_names) (η κ : gname) (w : dictionary_world Id)
    (roots : gmultiset Id) (x key value : Id) (header : sequence_header Id) (xs : cells Id).

  Lemma active_roots γ η κ w roots x q header xs stamp size index hashes key value :
    active_pair (combined stamp size index hashes xs) (key,value) ->
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x q header xs -∗
    ⌜live (sequence_heap (sequence_part w)) key /\ live (sequence_heap (sequence_part w)) value⌝.
  Proof.
    iIntros (Hactive) "Hs Hx". iDestruct (dictionary_live with "Hs Hx") as %Hlive.
    apply active_entries in Hactive. destruct (pair_in_refs _ _ _ Hactive) as [Hk Hv].
    iPureIntro. split; by apply Hlive.
  Qed.

  (* A deletion transfers the two detached table edges to temporary
     roots. Releasing these cannot consume a separately captured key,
     including when the old value was the very same object. *)
  Lemma drop_extra γ η κ w roots x :
    dictionary_store γ η κ w (roots ⊎ {[+ x +]}) -∗ root γ x ==∗ dictionary_store γ η κ w roots.
  Proof.
    iIntros "Hs Hx".
    iMod (release_dictionary_root with "Hs Hx") as "Hs".
    have Hrs : (roots ⊎ {[+ x +]}) ∖ {[+ x +]} = roots.
    { apply gmultiset_eq. intros z. rewrite multiplicity_difference multiplicity_disj_union. lia. }
    by rewrite Hrs.
  Qed.

  Lemma delete_during_comparison γ η κ w roots x header xs equal key resident old :
    find_cell equal key xs = Some (resident,old) ->
    let updated := remove_cell equal key xs in
    let after := put_dictionary w x header updated in
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x 1 header xs -∗
    root γ resident ==∗
    dictionary_store γ η κ after roots ∗ dictionary_fact γ κ x 1 header updated ∗
    root γ resident ∗ ⌜live (sequence_heap (sequence_part after)) resident⌝.
  Proof.
    iIntros (Hfind updated after) "Hs Hx Hr".
    iMod (delete_dictionary_item equal _ _ _ _ _ _ _ _ _ _ _ Hfind with "Hs Hx")
      as "(Hs & Hx & Hkey & Hvalue)".
    iMod (drop_extra with "Hs Hvalue") as "Hs". iMod (drop_extra with "Hs Hkey") as "Hs".
    iDestruct (dictionary_root_live with "Hs Hr") as %Hlive. iModIntro. by iFrame.
  Qed.

  Context {W P E : Type} {maximum : Z}.
  Variable m : probe_protocol W Id P E maximum.
  Variable view : W -> dictionary_world Id.
  Local Notation table w x := (contents m Dictionary w x).

  Lemma pin_candidate γ η κ state roots x q header xs key stamp size index hashes
      h pos i resident :
    table state x = combined stamp size index hashes xs ->
    plan m Dictionary x key h pos state = CompareResident stamp i resident ->
    dictionary_store γ η κ (view state) roots -∗ dictionary_fact γ κ x q header xs ==∗
    dictionary_store γ η κ (view state) (roots ⊎ {[+ resident +]}) ∗
    dictionary_fact γ κ x q header xs ∗ root γ resident.
  Proof.
    iIntros (Htable Hplan) "Hs Hx".
    apply captured_key in Hplan as [_ (r & Hrow & Hkey & _)].
    rewrite Htable in Hrow. apply cell_entry in Hrow as (k & v & Hcell & ->).
    simpl in Hkey. subst k.
    have Hactive : active_pair (combined stamp size index hashes xs) (resident,v).
    { apply active_index. by exists i. }
    iDestruct (active_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactive with "Hs Hx") as %[Hlive _].
    iMod (acquire_dictionary_root _ _ _ _ _ resident Hlive with "Hs") as "[Hs Hr]".
    iModIntro. by iFrame.
  Qed.

  Lemma pin_answer γ η κ state roots x q header xs key stamp size index hashes
      initial value :
    table state x = combined stamp size index hashes xs ->
    value_lookup m x key initial (Returned (Some value)) state ->
    dictionary_store γ η κ (view state) roots -∗ dictionary_fact γ κ x q header xs ==∗
    dictionary_store γ η κ (view state) (roots ⊎ {[+ value +]}) ∗
    dictionary_fact γ κ x q header xs ∗ root γ value.
  Proof.
    iIntros (Htable Hlookup) "Hs Hx".
    apply value_active in Hlookup as (resident & Hactive). rewrite Htable in Hactive.
    iDestruct (active_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactive with "Hs Hx") as %[_ Hlive].
    iMod (acquire_dictionary_root _ _ _ _ _ value Hlive with "Hs") as "[Hs Hv]".
    iModIntro. by iFrame.
  Qed.
End Storage.
