From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage
  SequenceProducts GraphCollection GraphCollectionAPI GraphIndex GraphList GraphListEdit
  GraphListRelease ListFinalizer.
From SnakeEyes.Iris Require Import Contract Array Ownership GraphHandles Realization
  GraphList GraphListAccess GraphListClient GraphListEdit GraphListRelease.

Section Lists.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation ops := (operations cfg).
  Local Notation loan := (graph_handle γ).
  Local Notation hold := (root γ).
  Local Notation state_at := (managed cfg γ η δ ζ).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation handler := (binding Σ Id unit).
  Implicit Types (w after : state) (rs : gmultiset Id) (x y : Id)
    (i : Z) (xs : list Id) (h : sequence_header Id).
  Variable profile : edit_profile cfg.
  Variable watched target : Id.
  Local Notation effect := (ListFinalizer.result watched target cfg profile).
  Local Notation observe := (ListFinalizer.observe watched target).
  Local Notation reserve := (missing profile).
  Local Notation report := (GraphListRelease.status cfg reserve).

  (* A finalizer reenters the list implementation through a strong
     read and a borrowed append. An internal allocation exception is
     cleared before returning to the surrounding release. *)
  Lemma append_head w rs h y xs :
    row w target h (y :: xs) ->
    state_at w rs None ==∗
    state_at (callback target cfg profile w h y xs) rs None.
  Proof.
    iIntros (Hrow) "Hw".
    have Hxs := public_contents ops _ _ _ _ _ Hrow.
    iMod (GraphListClient.read cfg γ η δ ζ profile w rs target (y :: xs) 0 Hxs
      with "Hw") as "[Hw Hy]".
    iMod (GraphListEdit.update cfg γ η δ ζ profile w (rs ⊎ {[+ y +]}) target h
      (y :: xs) (Insert None y) Hrow with "Hw Hy") as "[Hw Hy]".
    iEval (rewrite append_result) in "Hw".
    rewrite /callback. destruct (admit_size profile w target (S (length (y :: xs)))).
    - by iApply (consume cfg γ η δ ζ _ _ _ y with "Hw Hy").
    - iMod (consume cfg γ η δ ζ w rs (Some (memory cfg)) y with "Hw Hy") as "Hw".
      by iApply (GraphList.clear cfg γ η δ ζ with "Hw").
  Qed.

  (* Hold the displaced root for the entire callback. The guard tests
     the rest of the graph, excluding only this root. *)
  Lemma release w rs x :
    state_at w (rs ⊎ {[+ x +]}) None -∗ hold x ==∗ state_at (effect w rs x) rs None.
  Proof.
    iIntros "Hw Hx".
    rewrite /ListFinalizer.result.
    destruct (observe w rs x) as [[[h y] xs]|] eqn:He.
    - apply observed in He as (_ & _ & _ & Hrow).
      iMod (append_head w _ h y xs Hrow with "Hw") as "Hw".
      by iApply (consume cfg γ η δ ζ with "Hw Hx").
    - by iApply (consume cfg γ η δ ζ with "Hw Hx").
  Qed.

  Definition finalizer : handler.
  Proof.
    refine {| run := λ x Φ, (∃ w rs,
      state_at w (rs ⊎ {[+ x +]}) None ∗ hold x ∗
      (state_at (effect w rs x) rs None -∗ Φ tt))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (w rs) "(Hw & Hx & H)".
    iExists w,rs. iFrame. iIntros "Hw". by iApply "Hk"; iApply "H".
  Defined.

  Lemma realize_finalizer : realizable finalizer.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (w rs) "(Hw & Hx & Hk)".
    iMod (release with "Hw Hx") as "Hw". iModIntro. iExists tt. by iApply "Hk".
  Qed.

  Definition setter := GraphListRelease.replace cfg γ η δ ζ reserve finalizer.

  Lemma realize_setter : realizable setter.
  Proof. apply GraphListRelease.realize_replace, realize_finalizer. Qed.

  Hypothesis permits : forall x g g',
    allowed watched target x g g' -> on_item_release ops x g g'.

  Definition chose rs x w after := after = effect w rs x.

  Lemma finalizer_contract : ⊢ drops cfg γ η δ ζ chose finalizer.
  Proof.
    iIntros "!>" (w rs x) "Hw Hx". iExists w,rs. iFrame. iIntros "Hw".
    iExists (effect w rs x). iFrame. iPureIntro. split; last done.
    destruct (ListFinalizer.action watched target cfg profile w rs x) as [Hqueue Hact].
    split; first done. by apply permits.
  Qed.

  Lemma setter_contract :
    ⊢ list_set_spec table active loan (@eq Z) (retained_handle γ) setter.
  Proof.
    iApply (GraphListRelease.set_contract cfg γ η δ ζ reserve chose).
    iApply finalizer_contract.
  Qed.

  Definition outcome w rs x h xs i y :=
    let d := detached xs i y in
    (report d.1,effect (before_drop w x h xs i y) rs d.2).

  Lemma execute w rs x h xs i y :
    row w x h xs ->
    let r := outcome w rs x h xs i y in
    state_at w (rs ⊎ {[+ y +]}) None -∗ hold y ==∗
    state_at r.2 rs (pending r.1) ∗ ⌜list_replace table x xs w i y r.1 r.2⌝.
  Proof.
    iIntros (Hrow r) "Hw Hy".
    iPoseProof (GraphListRelease.run_replace cfg γ η δ ζ reserve chose finalizer
      w rs x h xs i y Hrow with "[] Hw Hy") as "H"; first iApply finalizer_contract.
    iMod (realize_setter _ _ with "H") as (out) "H".
    iDestruct "H" as (after [Hstep [Hout Hafter]]) "Hw".
    rewrite /chose in Hafter. subst out after.
    iModIntro. iSplit; first done. by iPureIntro.
  Qed.
End Lists.
