From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length Safety.

(* One observation for logical and foreign callers of a profile's
   length operation. Keep the exact observation at this world even
   when the caller knows no slot when proving its program. *)
Definition predicts_length {Id} (limit : Z) (fault : Id) (items : list Id)
    (known : option length_slot) (out : outcome Id) :=
  match known with
  | Some k => out = length_result (checked_length limit fault
      (match k with StoredLength => length items | Override n => n end))
  | None => match out with
            | Returned z => (0 <= z <= limit)%Z
            | Raised e => e = fault
            end
  end.

Section Observation.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Implicit Types (x : Id) (w : sequence_state Id) (items : list Id)
    (header : sequence_header Id) (family : array_kind) (known : option length_slot).

  Definition size_observation w x items known out :=
    out = length_result (inspect_length limit fault w x) ∧
    predicts_length limit fault items known out.

  Lemma read_observation w x header family items known :
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published family items) ->
    slot_evidence w (sequence_class header) known ->
    size_observation w x items known (length_result (inspect_length limit fault w x)).
  Proof.
    intros Hconsistent Hrow Hslot. split; first done.
    destruct known as [k|]; rewrite /predicts_length.
    - by rewrite (published_length limit fault w x header family items k Hconsistent Hrow Hslot).
    - destruct (inspect_length limit fault w x) as [n|e] eqn:Hout.
      + split; [apply length_nonnegative|apply Ssize.ssize_range].
      + exact (inspection_failure limit fault w x e Hout).
  Qed.

  Definition size_exit x header family items known out σ :=
    exit_valid objects out σ ∧
    size_observation σ.1 x items known out ∧
    payloads (storage σ.1) !! x = Some (header,Published family items) ∧
    slot_evidence σ.1 (sequence_class header) known.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation state := (graph_runtime objects γ id (sequence_extra fault γ η)).
  Local Notation seq := (sequence_type γ η).

  Definition observed_sequence x header family items known :
      postcondition Σ (sequence_state Id) Id :=
    λ after out, (⌜size_observation after x items known out⌝ ∗
      seq header family items known after x)%I.

  Lemma observe_exit x header family items known w out :
    state w (pending_error out) -∗ observed_sequence x header family items known w out -∗
    ⌜size_exit x header family items known out (w,pending_error out)⌝.
  Proof.
    iIntros "Hw [%Hout [Hpub %Hslot]]".
    iDestruct (graph_exit objects Σ γ (sequence_extra fault γ η) w out with "Hw") as %Hvalid.
    iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[Hs _]".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow. done.
  Qed.

  (* This is the shared proof. A binding chooses its own handle and
     state representation and exposes the common graph when needed.
     No machine token is required of a foreign implementation. *)
  Lemma run_observed_size {Handle} (runtime : sequence_state Id -> option Id -> iProp Σ)
      (receiver : Handle -> Id -> iProp Σ) entry p x w header family items known :
    (∀ before, runtime before None -∗ state before None) ->
    generic_size_spec limit (lookup_length model) (missing_length model) (invoke_length model)
      runtime receiver entry -∗
    seq header family items known w x -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, observed_sequence x header family items known w (length_result out) ∗
      receiver p x ∗ runtime w (pending_error out))%I.
  Proof.
    iIntros (Hproject) "Hsize [Hpub %Hslot] Hp Hw".
    iAssert ⌜size_observation w x items known (length_result (inspect_length limit fault w x))⌝%I
      as %Hreading.
    { iPoseProof (Hproject w with "Hw") as "Hgraph".
      iDestruct (observe_sequence with "Hgraph Hpub") as %[Hvalid Hrow].
      iPureIntro. exact (read_observation w x header family items known Hvalid Hrow Hslot). }
    iApply (run_unary with "Hsize Hp Hw"). iIntros (out after Hstep) "Hp Hw".
    apply size_exact in Hstep as [-> ->].
    rewrite /observed_sequence /sequence_type. by iFrame.
  Qed.

  Context `{!ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable δ : gname.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs model γ δ objects aux).

  Lemma type_size_post Γ zs i x header family items known Q :
    names Γ !! i = Some x ->
    (∀ w, evidence Γ w -∗ seq header family items known w x) ->
    (∀ after out, observed_sequence x header family items known after out -∗ Q after out) ->
    check Γ zs (ReturnLength i) Q.
  Proof.
    intros Hi Hlocal Hpost. eapply TyLength; first exact Hi.
    iIntros (w) "Hx Hw Htypes".
    iPoseProof (Hlocal w with "Htypes") as "Hseq".
    iPoseProof (run_observed_size (physical δ state) (logical_handle (root γ))
      (length_entry model δ) x x w header family items known
      with "[] Hseq [Hx] Hw") as "H".
    - by iIntros (before) "[_ $]".
    - iApply length_contract.
    - by iFrame.
    - iApply (run_wand (length_entry model δ) with "H"). iIntros (out) "(HQ & [_ Hx] & Hw)".
      iExists w. iFrame "Hw Hx". by iApply (Hpost with "HQ").
  Qed.

  Lemma type_observed_size Γ zs i x header family items known :
    names Γ !! i = Some x ->
    (∀ w, evidence Γ w -∗ seq header family items known w x) ->
    check Γ zs (ReturnLength i) (observed_sequence x header family items known).
  Proof. intros Hi Hlocal. eapply type_size_post; [exact Hi|exact Hlocal|]. by iIntros. Qed.
End Observation.
