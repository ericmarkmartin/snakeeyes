From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences.

Definition observed {Σ : gFunctors} {W Id : Type} (φ : outcome Id -> Prop) :
    postcondition Σ W Id := λ _ out, ⌜φ out⌝%I.

Definition bounded {Id} (limit : Z) (out : outcome Id) :=
  match out with Returned n => (0 <= n <= limit)%Z | Raised _ => True end.

Definition slot_evidence {Id} `{Countable Id} (w : sequence_state Id) (cls : Id)
    (known : option length_slot) :=
  match known with None => True | Some k => slots w !! cls = Some k end.

Section Refinements.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Local Notation result := (api_result (length_value limit) Id).
  Implicit Types (x : Id) (w : sequence_state Id) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (Γ : env).

  Definition sequence_extra w (_ : option Id) :=
    (⌜consistent (storage w)⌝ ∗ ghost_map_auth η 1 (payloads (storage w)) ∗ root γ fault)%I.
  Local Notation state := (graph_runtime objects γ id sequence_extra).

  (* The linear payload permission and the current slot fact are
     separate. A tuple can keep the former while losing the latter. *)
  Definition sequence_type header family items known : refinement Σ (sequence_state Id) Id :=
    λ w x, (published γ η x 1 header family items ∗
      ⌜slot_evidence w (sequence_class header) known⌝)%I.

  Definition initial x header family items known : env :=
    [(x,sequence_type header family items known)].
  Definition aliases x header family items known : env :=
    (x,unknown) :: initial x header family items known.

  Lemma alias_evidence x header family items known w :
    evidence (aliases x header family items known) w ⊣⊢
    published γ η x 1 header family items ∗ ⌜slot_evidence w (sequence_class header) known⌝.
  Proof. by rewrite /evidence /aliases /initial !big_sepL_cons big_sepL_nil /= left_id right_id. Qed.

  Lemma state_store w err :
    state w err ⊣⊢ ∃ rs, sequence_store γ η (storage w) rs ∗
      root γ fault ∗ indicator_root γ id err.
  Proof.
    iSplit.
    - iIntros "(Hg & %Hok & Ha & Hfault)". iDestruct "Hg" as (rs) "[Hs He]".
      iExists rs. by iFrame.
    - iDestruct 1 as (rs) "((%Hok & Hs & Ha) & Hfault & He)".
      iFrame "Ha Hfault". iSplitL "Hs He"; first by iExists rs; iFrame. done.
  Qed.

  Lemma observe_sequence x header family items w :
    state w None -∗ published γ η x 1 header family items -∗
    ⌜consistent (storage w) ∧
      payloads (storage w) !! x = Some (header,Published family items)⌝.
  Proof.
    rewrite state_store. iIntros "Hs Hpub". iDestruct "Hs" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow. iDestruct "Hs" as "[%Hok _]". done.
  Qed.

  Lemma state_unchanged w after :
    storage after = storage w -> state w None -∗ state after None.
  Proof. intros Heq. rewrite !state_store Heq. by iIntros "$". Qed.

  Lemma raise_fault w : state w None ==∗ state w (Some fault).
  Proof.
    rewrite !state_store. iDestruct 1 as (rs) "(Hs & Hfault & _)".
    iDestruct "Hs" as "(%Hok & Hs & Ha)".
    iMod (root_duplicate with "Hs Hfault") as "(Hs & Hfault & He)".
    iModIntro. iExists _. by iFrame.
  Qed.

  Lemma supports_lengths : ⊢ supports_action (size_action model) state (root γ).
  Proof.
    iIntros "!>" (x w) "Hx Hw". iSplit.
    { iPureIntro. exists (inspect_length limit fault w x), w. by apply size_exact. }
    iIntros (out after Hcall). apply size_exact in Hcall as [-> ->]. iFrame "Hx".
    destruct (inspect_length limit fault w x) as [n|e] eqn:Hr; first done.
    have -> := inspection_failure limit fault w x e Hr. by iApply raise_fault.
  Qed.

  Lemma length_contract :
    ⊢ generic_size_spec limit (lookup_length model) (missing_length model) (invoke_length model)
      (physical δ state) (logical_handle (root γ)) (length_entry model δ).
  Proof. iApply implement_length. iApply supports_lengths. Qed.

  Lemma unknown_length Γ i x :
    names Γ !! i = Some x ->
    typed model γ δ objects sequence_extra Γ (ReturnLength i) (observed (bounded limit)).
  Proof.
    intros Hi. eapply TyLength; first exact Hi.
    eapply typed_by_contract with (P := λ _, True); first exact length_contract.
    - by iIntros (w) "_ _".
    - iIntros (w [n|e] after _ Hcall) "_"; last done.
      iPureIntro. split; [apply length_nonnegative|apply Ssize.ssize_range].
  Qed.

  Lemma exact_length x header family items k n :
    (match k with StoredLength => length items | Override answer => answer end) = n ->
    (Z.of_nat n <= limit)%Z ->
    typed model γ δ objects sequence_extra (aliases x header family items (Some k))
      (ReturnLength 1) (observed (λ out, out = Returned (Z.of_nat n))).
  Proof.
    intros Hn Hbound. eapply TyLength with (x := x); first done.
    eapply typed_by_contract with (P := λ w, inspect_length limit fault w x = checked_length limit fault n);
      first exact length_contract.
    - iIntros (w) "Hw Henv". iEval (rewrite alias_evidence) in "Henv".
      iDestruct "Henv" as "[Hpub %Hslot]".
      iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
      iPureIntro. rewrite -Hn. exact (published_length limit fault w x header family items k
        Hvalid Hrow Hslot).
    - iIntros (w out after Hpre Hstep) "_". apply size_exact in Hstep as [-> _].
      iPureIntro. rewrite Hpre. by apply checked_value.
  Qed.
End Refinements.
