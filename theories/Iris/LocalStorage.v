From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ThreadLocal.
From SnakeEyes.Iris Require Import ThreadLocal.

Definition localΣ (A : Type) `{Countable Native} : gFunctors :=
  #[ghost_varΣ (option key_phase); ghost_mapΣ (nat * worker_id Native) A].

Record local_names := LocalNames { phase_name : gname; cells_name : gname }.

Section LocalStorage.
  Context {A : Type} `{Countable Native, !ghost_varG Σ (option key_phase),
    !ghost_mapG Σ (nat * worker_id Native) A}.
  Variable empty : A.
  Implicit Types (γ : local_names) (q : Qp) (n : nat) (w : worker_id Native)
    (workers : gset (worker_id Native)) (m : gmap (nat * worker_id Native) A)
    (a old : A) (st : key_phase).

  Definition key_ticket γ q st : iProp Σ := ghost_var (phase_name γ) (q/2) (Some st).
  Definition key_freed γ : iProp Σ := ghost_var (phase_name γ) 1 (None : option key_phase).
  Definition key_cell γ n w a : iProp Σ := ((n,w) ↪[cells_name γ] a)%I.
  Definition key_storage γ st m : iProp Σ :=
    (⌜valid_history st m⌝ ∗ ghost_var (phase_name γ) (1/2) (Some st) ∗
      ghost_map_auth (cells_name γ) 1 m)%I.

  Global Instance key_ticket_fractional γ st : Fractional (λ q, key_ticket γ q st).
  Proof. intros p q. rewrite /key_ticket Qp.div_add_distr. apply (ghost_var_fractional (phase_name γ) (Some st)). Qed.

  Global Instance key_ticket_as_fractional γ q st :
    AsFractional (key_ticket γ q st) (λ q, key_ticket γ q st) q.
  Proof. split; [done|apply _]. Qed.

  Lemma allocate_key :
    ⊢ |==> ∃ γ, key_storage γ (dormant 0) ∅ ∗ key_ticket γ 1 (dormant 0).
  Proof.
    iMod (ghost_var_alloc (Some (dormant 0))) as (p) "[Hp Hk]".
    iMod (ghost_map_alloc_empty (K:=nat * worker_id Native) (V:=A)) as (c) "Hc".
    iModIntro. iExists (LocalNames p c). rewrite /key_storage /key_ticket /=. iFrame.
    iPureIntro. intros n w a. rewrite lookup_empty. discriminate.
  Qed.

  Lemma current_phase γ st st' q m :
    key_storage γ st m -∗ key_ticket γ q st' -∗ ⌜st = st'⌝.
  Proof.
    iIntros "(_ & Hp & _) Hq". iDestruct (ghost_var_agree with "Hp Hq") as %[= ->]. done.
  Qed.

  Lemma free_key γ st m :
    key_storage γ st m -∗ key_ticket γ 1 st ==∗ key_freed γ.
  Proof.
    iIntros "(_ & Hp & _) Hk". rewrite /key_ticket.
    iCombine "Hp Hk" as "H". iApply (ghost_var_update with "H").
  Qed.

  Lemma freed_no_ticket γ q st : key_freed γ -∗ key_ticket γ q st -∗ False.
  Proof.
    iIntros "H Hk". iDestruct (ghost_var_agree with "H Hk") as %Hbad. discriminate.
  Qed.

  Lemma delete_key γ st m :
    key_storage γ st m -∗ key_ticket γ 1 st ==∗
    key_storage γ (after_delete st) m ∗ key_ticket γ 1 (after_delete st).
  Proof.
    iIntros "(%Hvalid & Hp & Hm) Hk".
    iMod (ghost_var_update_halves (Some (after_delete st)) with "Hp Hk") as "[Hp Hk]".
    iModIntro. rewrite /key_storage /key_ticket. iFrame. iPureIntro. by apply valid_deletion.
  Qed.

  (* Slots can also be issued for later workers, provided this
     generation has no existing cell in the history. *)
  Lemma issue_cells γ n workers m :
    (forall w, w ∈ workers -> m !! (n,w) = None) ->
    key_storage γ (created n) m ==∗
    ∃ m', key_storage γ (created n) m' ∗ initial_cells key_cell empty γ n workers.
  Proof.
    revert m. induction workers as [|w workers Hfresh IH] using set_ind_L.
    - iIntros (m _) "H". iModIntro. iExists m. iFrame. by rewrite /initial_cells big_sepS_empty.
    - iIntros (m Hmiss) "(%Hvalid & Hp & Hm)".
      iMod (ghost_map_insert (n,w) empty with "Hm") as "[Hm Hw]"; first by apply Hmiss; set_solver.
      iAssert (key_storage γ (created n) (write_local n m w empty)) with "[Hp Hm]" as "H".
      { rewrite /key_storage /write_local. iFrame. iPureIntro. by apply valid_write. }
      iMod (IH with "H") as (m') "[H Hrest]".
      { intros u Hu. rewrite /write_local lookup_insert_ne; first by apply Hmiss; set_solver.
        intros [= ->]. done. }
      iModIntro. iExists m'. iFrame "H". rewrite /initial_cells big_sepS_insert //.
      iSplitL "Hw"; done.
  Qed.

  Lemma create_key γ st m workers ok :
    can_create st ok ->
    key_storage γ st m -∗ key_ticket γ 1 st ==∗
    ∃ m', key_storage γ (after_create st ok) m' ∗ key_ticket γ 1 (after_create st ok) ∗
      if new_slots st ok then initial_cells key_cell empty γ (key_epoch st) workers else True.
  Proof.
    iIntros (Hcan) "(%Hvalid & Hp & Hm) Hk".
    iMod (ghost_var_update_halves (Some (after_create st ok)) with "Hp Hk") as "[Hp Hk]".
    iAssert (key_storage γ (after_create st ok) m) with "[Hp Hm]" as "H".
    { rewrite /key_storage. iFrame. iPureIntro. by apply valid_creation. }
    destruct st as [n []], ok; simpl; try (iModIntro; iExists m; iFrame; done).
    iMod (issue_cells γ n workers with "H") as (m') "[H Hcells]".
    { intros w _. by apply fresh_epoch. }
    iModIntro. iExists m'. by iFrame.
  Qed.

  Lemma read_cell γ n m q w a :
    key_storage γ (created n) m -∗ key_ticket γ q (created n) -∗ key_cell γ n w a -∗
    ⌜read_local empty n m w = a⌝.
  Proof.
    iIntros "(_ & _ & Hm) _ Hw". iDestruct (ghost_map_lookup with "Hm Hw") as %Hlookup.
    iPureIntro. by rewrite /read_local Hlookup.
  Qed.

  Lemma write_cell γ n m q w old a :
    key_storage γ (created n) m -∗ key_ticket γ q (created n) -∗ key_cell γ n w old ==∗
    key_storage γ (created n) (write_local n m w a) ∗ key_ticket γ q (created n) ∗ key_cell γ n w a.
  Proof.
    iIntros "(%Hvalid & Hp & Hm) Hk Hw".
    iMod (ghost_map_update a with "Hm Hw") as "[Hm Hw]".
    iModIntro. rewrite /key_storage /write_local. iFrame. iPureIntro. by apply valid_write.
  Qed.

  Lemma obsolete_ticket γ n q m :
    key_storage γ (created (S n)) m -∗ key_ticket γ q (created n) -∗ False.
  Proof.
    iIntros "Hs Ht". iDestruct (current_phase with "Hs Ht") as %[= Hbad].
    iPureIntro. lia.
  Qed.

  (* Worker-local writes require no other worker's ticket or cell. *)
  Lemma isolated_write γ n m w u old a b :
    key_storage γ (created n) m -∗ key_ticket γ 1 (created n) -∗
    key_cell γ n w old -∗ key_cell γ n u b ==∗
    ∃ m', key_storage γ (created n) m' ∗ key_ticket γ 1 (created n) ∗
      key_cell γ n w a ∗ key_cell γ n u b ∗
      ⌜read_local empty n m' w = a /\ read_local empty n m' u = b⌝.
  Proof.
    iIntros "Hs [Hw Hu] Ha Hb".
    iMod (write_cell _ _ _ _ _ _ a with "Hs Hw Ha") as "(Hs & Hw & Ha)".
    iDestruct (read_cell with "Hs Hu Hb") as %Hother.
    iAssert (key_ticket γ 1 (created n)) with "[Hw Hu]" as "Hk".
    { iSplitL "Hw"; done. }
    iModIntro. iExists (write_local n m w a). iSplitL "Hs"; first done. iFrame. iPureIntro.
    split; [apply read_written|done].
  Qed.

  (* Retaining a claim from a previous generation does not entail a
     claim to an updated or recreated key's contents. *)
  Lemma recreate_key γ n m w a :
    key_storage γ (created n) m -∗ key_ticket γ 1 (created n) -∗ key_cell γ n w a ==∗
    ∃ m', key_storage γ (created (S n)) m' ∗ key_ticket γ 1 (created (S n)) ∗
      key_cell γ (S n) w empty ∗ key_cell γ n w a ∗ ⌜read_local empty (S n) m' w = empty⌝.
  Proof.
    iIntros "Hs Hk Ha". iMod (delete_key with "Hs Hk") as "[Hs Hk]".
    iMod (create_key γ (dormant (S n)) m {[w]} true with "Hs Hk") as (m') "(Hs & Hk & Hw)";
      first done.
    rewrite /initial_cells /= big_sepS_singleton.
    iDestruct (read_cell with "Hs Hk Hw") as %Hnew.
    iModIntro. iExists m'. iSplitL "Hs"; first done. by iFrame.
  Qed.
End LocalStorage.
