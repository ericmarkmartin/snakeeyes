From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing Text CodeNames.
From SnakeEyes.Iris Require Import Ownership RootList Tracing.

Section Names.
  Context `{Countable Id, !objectsG Σ Id}.
  Implicit Types (γ : object_names) (h : object_heap Id) (rs : gmultiset Id)
    (code tuple x : Id) (table : code_names Id) (constants : list Id).

  (* Two tables may alias, and each may repeat a value. A frame retains
     one reference per occurrence. Its code owner remains independent. *)
  Lemma acquire_code_tables γ h rs code ne names ce consts table constants :
    code_table h code ne names (name_ids table) ->
    code_table h code ce consts constants ->
    object_store γ h rs -∗ root γ code ==∗
    object_store γ h (rs ⊎ list_to_set_disj (name_ids table ++ constants)) ∗
    root γ code ∗ list_roots γ (name_ids table) ∗ list_roots γ constants.
  Proof.
    iIntros (Hnames Hconsts) "Hs Hcode".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iMod (acquire_list_roots _ _ _ (name_ids table ++ constants) with "Hs") as "[Hs Hr]".
    { apply Forall_app. split; eapply code_table_live; eassumption. }
    rewrite list_roots_app. by iFrame.
  Qed.

  Lemma release_code_tables γ h rs table constants :
    object_store γ h (rs ⊎ list_to_set_disj (name_ids table ++ constants)) -∗
    list_roots γ (name_ids table) -∗ list_roots γ constants ==∗ object_store γ h rs.
  Proof.
    iIntros "Hs Hn Hc".
    iMod (release_list_roots _ _ _ (name_ids table ++ constants) with "Hs [Hn Hc]") as "Hs".
    { rewrite list_roots_app. by iFrame. }
    have Heq : ((rs ⊎ list_to_set_disj (name_ids table ++ constants))
      ∖ list_to_set_disj (name_ids table ++ constants)) = rs by multiset_solver.
    iEval (rewrite Heq) in "Hs". done.
  Qed.

  Lemma retain_name {W E} (tm : text_model W Id E) w γ h rs table i x key :
    names_valid tm w table -> name_at table i = Some (x, key) ->
    object_store γ h rs -∗ list_roots γ (name_ids table) ==∗
    object_store γ h (rs ⊎ {[+ x +]}) ∗ list_roots γ (name_ids table) ∗
    root γ x ∗ ⌜valid_text key /\ payload tm w x = Some key⌝.
  Proof.
    iIntros (Hnames Hi) "Hs Hn".
    iMod (retain_list_member _ _ _ _ x with "Hs Hn") as "($ & $ & $)".
    { eapply list_elem_of_lookup_2. by eapply name_index. }
    iModIntro. iPureIntro. eapply name_payload; eassumption.
  Qed.

  (* Tracing needs only the code root, even between active frames. *)
  Lemma trace_code_table γ h rs code edge tuple entries :
    code_table h code edge tuple entries ->
    tracing_state γ h rs -∗ root γ code ==∗
    tracing_state γ (sweep h rs) rs ∗ root γ code ∗
    ⌜code_table (sweep h rs) code edge tuple entries⌝ ∗
    ⌜Forall (live (sweep h rs)) entries⌝.
  Proof.
    iIntros (Htable) "[Hs Hfacts] Hc".
    iDestruct (trace_valid with "Hs") as %[Hh Hrs].
    iDestruct (root_present with "Hs Hc") as %Hc.
    have Hnext := code_table_sweep h rs code edge tuple entries Hh Hrs ltac:(by apply ReachRoot) Htable.
    iMod (trace_sweep with "[$Hs $Hfacts]") as "($ & _ & _)".
    iModIntro. iFrame. iPureIntro. split; first done.
    eapply code_table_live; last exact Hnext. exact (proj1 (sweep_valid _ _ Hh Hrs)).
  Qed.
End Names.
