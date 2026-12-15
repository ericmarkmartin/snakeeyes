From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Number Mutation HashProbe
  SetRemoval.
From SnakeEyes.Iris Require Import Contract Effects Loan Publication Methods ObjectCall LengthConversion
  ReleaseAll CollectionCall TableLookup Mutation.

Section Removal.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable r : removal_backend W O E.
  Variable data : table_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation tables := (removing m r data).
  Local Notation valid := (mutable_set data).
  Local Notation table w x := (contents m SetTable w x).
  Local Notation release := (drop_value_spec runtime hold (release_key m)).
  Local Notation result := (api_result O E).

  (* Detachment lends each former table edge to the release loop.
     Mutations by a finalizer cannot change this list of pending drops. *)
  Definition detach_spec (reset : binding Σ O (list O)) : iProp Σ :=
    (□ ∀ x w, ⌜valid w x⌝ -∗ hold x -∗ runtime w None -∗
      run reset x (λ items, ∃ mid, ⌜items = members (table w x)⌝ ∗ ⌜detach m r x w mid⌝ ∗
        hold x ∗ ([∗ list] key ∈ items, hold key) ∗ runtime mid None))%I.

  Definition clear_binding (reset : binding Σ O (list O)) (drop : binding Σ O unit) :=
    loan_binding reset (drain_binding drop).

  Lemma implement_clear reset drop :
    detach_spec reset -∗ release drop -∗ clear_spec runtime (logical_handle hold) valid
      (clear m r) (clear_binding reset drop).
  Proof.
    iIntros "#Hreset #Hdrop !>" (x obj w Hvalid) "[-> Hx] Hw".
    iApply (run_wand reset with "(Hreset [//] Hx Hw)"). iIntros (items) "H".
    iDestruct "H" as (mid -> Hdetach) "(Hx & Hitems & Hw)".
    iPoseProof (run_release_all runtime hold (release_key m) drop _ None mid
      with "Hdrop Hitems Hw") as "H".
    iApply (run_wand (drain_binding drop) with "H"). iIntros (_) "H".
    iDestruct "H" as (after Hrelease) "Hw". iSplitL "Hx"; first by iFrame.
    iExists after. iFrame. iPureIntro. by exists mid.
  Qed.

  (* Discard already knows the resident identity from a validated
     probe. Removing it leaves the cursor alone and drops that root. *)
  Definition withdraw_spec (remove : binding Σ (O * O) unit) : iProp Σ :=
    (□ ∀ x key w, ⌜valid w x⌝ -∗ ⌜∃ v, active_pair (table w x) (key,v)⌝ -∗
      hold x -∗ runtime w None -∗
      run remove (x,key) (λ _, ∃ mid, ⌜withdraw m r x key w mid⌝ ∗
        hold x ∗ hold key ∗ runtime mid None))%I.

  Definition detach_one (remove : binding Σ (O * O) unit) (drop : binding Σ O unit)
      : binding Σ (O * O) unit.
  Proof.
    refine {| run := λ a Φ, run remove a (λ _, run drop a.2 Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_withdraw remove drop :
    withdraw_spec remove -∗ release drop -∗
    removal_spec m tables runtime hold (detach_one remove drop).
  Proof.
    iIntros "#Hremove #Hdrop !>" (x key w Hvalid Hactive) "Hx Hw".
    iApply (run_wand remove with "(Hremove [//] [//] Hx Hw)").
    iIntros (_) "H". iDestruct "H" as (mid Hremoved) "(Hx & Hkey & Hw)".
    iApply (run_wand drop with "(Hdrop Hkey Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after. iFrame.
    iPureIntro. by exists mid.
  Qed.

  (* Pop scans from the saved finger, skipping empty and deleted
     entries. A hit transfers its root directly to the caller. *)
  Definition select_spec (peek : binding Σ O (option (Z * O))) : iProp Σ :=
    (□ ∀ x w, ⌜valid w x⌝ -∗ hold x -∗ runtime w None -∗
      run peek x (λ answer, ⌜answer = selected m r w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition extract_spec (take : binding Σ (O * Z) unit) : iProp Σ :=
    (□ ∀ x w i key, ⌜valid w x⌝ -∗ ⌜selected m r w x = Some (i,key)⌝ -∗
      hold x -∗ runtime w None -∗ run take (x,i) (λ _, ∃ after,
        ⌜replace m r x (unlinked (table w x) i) (i + 1)%Z w after⌝ ∗
        hold x ∗ hold key ∗ runtime after None))%I.

  Definition missing_spec (raise : binding Σ unit E) : iProp Σ :=
    (□ ∀ x w, ⌜valid w x⌝ -∗ ⌜selected m r w x = None⌝ -∗
      runtime w None -∗ run raise tt (λ e, ∃ after, ⌜missing r w e after⌝ ∗
        runtime after (Some e)))%I.

  Definition pop_binding (peek : binding Σ O (option (Z * O))) (take : binding Σ (O * Z) unit)
      (raise : binding Σ unit E) : binding Σ O result.
  Proof.
    refine {| run := λ x Φ, run peek x (λ answer, match answer with
      | Some (i,key) => run take (x,i) (λ _, Φ (Returned key))
      | None => run raise tt (λ e, Φ (Raised e))
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand peek with "H").
    iIntros ([[i key]|]) "H".
    - iApply (run_wand take with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand raise with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Definition pop_spec (entry : binding Σ O result) : iProp Σ :=
    (□ ∀ x w, ⌜valid w x⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime entry x (pop m r x) w
        (λ out _, hold x ∗ success_refs hold out))%I.

  Lemma implement_pop peek take raise :
    select_spec peek -∗ extract_spec take -∗ missing_spec raise -∗
    pop_spec (pop_binding peek take raise).
  Proof.
    iIntros "#Hpeek #Htake #Hraise !>" (x w Hvalid) "Hx Hw".
    iApply (run_wand peek with "(Hpeek [//] Hx Hw)"). iIntros (answer) "(-> & Hx & Hw)".
    destruct (selected m r w x) as [[i key]|] eqn:Hanswer.
    - iPoseProof ("Htake" $! x w i key with "[//] [//] Hx Hw") as "H".
      iApply (run_wand take with "H"). iIntros (_) "H".
      iDestruct "H" as (after Hreplace) "(Hx & Hkey & Hw)".
      iExists after. iFrame. iPureIntro. by rewrite /pop Hanswer.
    - iPoseProof ("Hraise" $! x w with "[//] [//] Hw") as "H".
      iApply (run_wand raise with "H"). iIntros (e) "H".
      iDestruct "H" as (after Hmiss) "Hw". iExists after. iFrame.
      iPureIntro. by apply pop_raised.
  Qed.

  Context {H V : Type}.
  Variable receive owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.

  Lemma export_clear resolve entry :
    loan_spec runtime receive hold resolve -∗
    clear_spec runtime (logical_handle hold) valid (clear m r) entry -∗
    set_clear_spec runtime receive tables (loan_binding resolve entry).
  Proof.
    iIntros "#Hresolve #Hentry !>" (p x w Hvalid) "Hp Hw".
    iApply (run_wand resolve with "(Hresolve Hp Hw)"). iIntros (v) "(-> & Hx & Hclose & Hw)".
    iPoseProof ("Hentry" $! x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iApply (run_wand entry with "H"). iIntros (_) "[[_ Hx] $]". by iApply "Hclose".
  Qed.

  Lemma export_pop resolve entry publish :
    loan_spec runtime receive hold resolve -∗ pop_spec entry -∗
    publication_spec runtime hold denotes owns publish -∗
    set_pop_spec runtime receive tables
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof.
    iIntros "#Hresolve #Hentry #Hpub !>" (p x w Hvalid) "Hp Hw".
    iApply (run_wand resolve with "(Hresolve Hp Hw)"). iIntros (v) "(-> & Hx & Hclose & Hw)".
    iApply (publish_run runtime hold denotes owns entry publish x (pop m r x) w
      (λ _ _, receive p x) with "Hpub").
    iApply (run_effect_wand with "(Hentry [//] Hx Hw)"). iIntros (out after _) "[Hx Hout]".
    iFrame "Hout". by iApply "Hclose".
  Qed.
End Removal.
