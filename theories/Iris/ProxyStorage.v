From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Collection Tracing
  SequenceStorage DictWalk DictStorage GraphExtension GraphProxy.
From SnakeEyes.Iris Require Import Contract Realization Ownership GraphHandles GraphIndicator
  GraphRoots GraphReplies CountedGraph DictWalk DictStorage DictionaryState DictionaryCount
  GraphExtension.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable p : proxy_config Id.
  Local Notation state := (dictionary_world Id).
  Local Notation slot := (candidate p).
  Local Notation hold := (root γ).
  Local Notation receive := (graph_handle γ).

  (* A freshly allocated identity has an exclusive record that can
     later be retired. No other table owns this record. *)
  Definition room (w : state) : iProp Σ :=
    match heap w !! slot with
    | None => ⌜is_class (heap w) (proxy_class p)⌝%I
    | Some None => retired γ slot
    | Some (Some d) => (⌜external_record w slot⌝ ∗ object_fact γ slot 1 d ∗
        ⌜∃ x, d = record p x⌝)%I
    end.
  Definition resources (w : state) :=
    (hold (type_error p) ∗ hold (memory_error p) ∗ room w)%I.
  Definition exact_state := counted γ η κ δ resources.
  Definition runtime (w : state) (err : option Id) : iProp Σ :=
    (∃ rs, exact_state w rs err)%I.

  Lemma prepared_state w rs err :
    exact_state w rs err -∗ ⌜prepared p w⌝.
  Proof.
    rewrite /exact_state storage. iIntros "(_ & _ & _ & _ & Hroom)".
    iIntros (Hfree). change (heap w !! slot = None) in Hfree.
    by rewrite /room Hfree.
  Qed.

  Lemma exceptions w rs err :
    exact_state w rs err -∗
    ⌜live (heap w) (type_error p) ∧ live (heap w) (memory_error p)⌝.
  Proof.
    rewrite /exact_state storage. iIntros "(Hs & _ & Hbad & Hoom & _)".
    iDestruct (dictionary_root_live with "Hs Hbad") as %Hbad.
    iDestruct (dictionary_root_live with "Hs Hoom") as %Hoom. by iPureIntro.
  Qed.

  Lemma allocate w rs x (Φ : unit -> iProp Σ) :
    fresh p w -> live (heap w) x -> exact_state w rs None -∗
    (exact_state (install p w x) rs None -∗ Φ tt) -∗
    run (create γ) (slot,record p x) Φ.
  Proof.
    iIntros (Hfresh Hlive) "Hw Hk".
    iDestruct (prepared_state with "Hw") as %Hready.
    rewrite /exact_state !storage.
    iDestruct "Hw" as "(Hs & He & Hbad & Hoom & _)".
    iApply (create_in_store γ η κ w rs slot (record p x) _ Hfresh
      (record_ready p w x Hfresh Hready Hlive) with "Hs").
    iIntros "Hs Hd %Hfree". iApply "Hk".
    iFrame "Hs He". rewrite /resources. iFrame "Hbad Hoom".
    rewrite /room /heap /install /= lookup_insert_eq.
    iFrame. iSplit; first done. iPureIntro. by exists x.
  Qed.

  Lemma initial_state w rs :
    fresh p w -> prepared p w ->
    dictionary_store γ η κ w rs -∗ error_slot γ δ None -∗
    hold (type_error p) -∗ hold (memory_error p) -∗ exact_state w rs None.
  Proof.
    iIntros (Hfresh Hready) "Hs He Hbad Hoom". rewrite /exact_state storage /resources.
    iFrame. change (heap w !! slot = None) in Hfresh.
    rewrite /room Hfresh. iPureIntro. by apply Hready.
  Qed.
End Storage.
