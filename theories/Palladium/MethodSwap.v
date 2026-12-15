From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Callbacks Refinement SlotProgram MethodEffect MethodRules MethodAppend.
From Stdlib Require Import Lia.

Definition replacing_method {Id} `{Countable Id} limit (fault : Id) tag :=
  effectful_methods (sequence_model limit fault) fault
    (replace_override tag (Install StoredLength) (Z.of_nat tag)).

Section Methods.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable tag : nat.
  Local Notation base := (sequence_model limit fault).
  Local Notation table := (replace_override tag (Install StoredLength) (Z.of_nat tag)).
  Local Notation active := (replacing_method limit fault tag).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs active γ δ objects aux).
  Local Notation both k := (aliases γ η x header family items (Some k)).
  Local Notation first := (Override tag).
  Local Notation second := StoredLength.
  Implicit Types (zs : list Z) (Q : postcondition Σ (sequence_state Id) Id).

  (* Lookup takes place before this callback rewrites its own slot.
     The selected method completes and the new slot evidence reaches
     the continuation. *)
  Lemma bind_replacing zs next Q :
    (Z.of_nat tag <= limit)%Z ->
    check (both second) (Z.of_nat tag :: zs) next Q ->
    check (both first) zs (BindLength 1 next) Q.
  Proof.
    intros Hbound Hnext. eapply TyBindLength with (x := x)
      (D := λ _, both second) (P := λ z, z = Z.of_nat tag);
      [done| |done|by intros z ->].
    eapply (method_operation base fault table γ objects aux (raise_fault _ _ _)
      _ x _ first (Install StoredLength) (Z.of_nat tag)); [apply select_alias|apply override_entry|].
    intros token. eapply operation_evidence.
    - apply (slot_operation fault γ η token x header family items (Some first) (Some second)
        (Install second) (λ _ _, False%I)). apply install_effective.
    - by iIntros (w) "$".
    - intros w [[]|e]; last by iIntros "[]".
      rewrite /method_result /raw_method_result pack_natural.
      rewrite /checked_length. destruct (decide _) as [Hfits|Hlarge].
      + by iIntros "$".
      + change (¬ (0 <= Z.of_nat tag <= limit)%Z) in Hlarge. lia.
  Qed.

  (* The second slot has no registered replacement. Recover the
     primitive contract using current evidence for this receiver. *)
  Lemma bind_after_replace zs next Q :
    (Z.of_nat (length items) <= limit)%Z ->
    check (both second) (Z.of_nat (length items) :: zs) next Q ->
    check (both second) zs (BindLength 0 next) Q.
  Proof.
    intros Hbound Hnext. eapply TyBindLength with (x := x)
      (D := λ _, both second) (P := λ z, z = Z.of_nat (length items));
      [done| |done|by intros z ->].
    eapply (fallback_operation base fault table).
    - iIntros (w) "Hw Henv".
      iDestruct (select_alias with "Hw Henv") as %Hslot.
      iPureIntro. intros k Hkey. change (effective_slot w x = Some k) in Hkey.
      rewrite Hslot in Hkey. by injection Hkey as <-.
    - intros token. eapply typed_by_contract with (P := λ w,
        length_result (inspect_length limit fault w x) = Returned (Z.of_nat (length items)));
        first apply length_contract.
      + iIntros (w) "Hw Henv". iEval (rewrite alias_evidence) in "Henv".
        iDestruct "Henv" as "[Hseq %Hslot]".
        iDestruct (observe_sequence with "Hw Hseq") as %[Hok Hrow].
        iPureIntro. rewrite (published_length limit fault _ _ _ _ _ second Hok Hrow Hslot).
        by apply checked_value.
      + iIntros (w out after Hout Hcall) "Henv". apply size_exact in Hcall as [-> ->].
        destruct (inspect_length limit fault w x) as [n|e]; last discriminate.
        injection Hout as Hz. by iFrame.
  Qed.

  Lemma measure_replacement zs next Q :
    (Z.of_nat tag <= limit)%Z -> (Z.of_nat (length items) <= limit)%Z ->
    check (both second) (Z.of_nat (length items) :: Z.of_nat tag :: zs) next Q ->
    check (initial γ η x header family items (Some second)) zs
      (Copy 0 (Call (Install first) 0 (BindLength 1 (BindLength 0 next)))) Q.
  Proof.
    intros Htag Hstored Hnext. eapply TyCopy with (x := x); first done.
    eapply TyCall with (x := x) (Δ := both first); [done|done| |].
    - apply slot_operation. apply install_effective.
    - apply bind_replacing; first done. by apply bind_after_replace.
  Qed.
End Methods.
