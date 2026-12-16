From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Length Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Named NamedEvaluation
  SlotProgram DrainProfile.

Local Open Scope string_scope.

Definition saved_count_body {Id : Type} (x : Id) :=
  NamedFrame [("self",x)] []
    (NBindLength "saved" "self" (NCall ClearList "self" (NReturnScalar "saved"))).

Definition saved_count_steps {A E} (n : api_result A E) :=
  match n with Returned _ => 3 | Raised _ => 1 end.

Section Program.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Local Notation base := (sequence_model limit fault).
  Local Notation machine := (named_machine (Name := string) base).
  Implicit Types (x : Id) (w : sequence_state Id) (hd : sequence_header Id)
    (items : list Id) (n : api_result (length_value limit) Id).

  (* The boundary exposes all terminating executions of the named
     body, converting the final scalar at the configured limit. *)
  Definition invoke_saved_count x w out after :=
    ∃ raw k, language.nsteps (Λ := machine) k ([saved_count_body x],(w,None)) []
      ([NamedFinished raw],(after,pending_error raw)) ∧ out = convert_scalar limit fault raw.

  Lemma saved_count_computes x hd w items n :
    payloads (storage w) !! x = Some (hd,Published ListPayload items) ->
    inspect_length limit fault w x = n ->
    computes base (saved_count_body x) (w,None) (saved_count_steps n)
      (length_result n) (drain_after x hd w n,pending_error (length_result n)).
  Proof.
    intros Hrow Hn.
    destruct n as [n|e].
    all: eapply computes_step;
      [eapply NBindLengthStep with (v := x) (r := inspect_length limit fault w x) (after := w);
        [done|by apply size_exact]
      |intros p σ Hstep; inversion Hstep; subst;
        lazymatch goal with
        | Hfetch : fetch _ _ = Some _, Hsize : size_action _ _ _ _ _ |- _ =>
          simpl in Hfetch; injection Hfetch as <-;
          by apply size_exact in Hsize as [-> ->]
        end
      |rewrite Hn].
    - eapply computes_call with (x := x) (after := clear_payload w x hd).
      + done.
      + by exists hd, items.
      + intros r final (header & ys & Heq & Hr & ->). rewrite Hrow in Heq.
        injection Heq as <- <-. done.
      + eapply computes_step; [apply NScalarStep; done| |apply computes_final].
        intros p σ Hstep. inversion Hstep; subst.
        lazymatch goal with
        | Hfetch : fetch _ _ = Some _ |- _ => simpl in Hfetch; by injection Hfetch as <-
        end.
    - apply computes_final.
  Qed.

  Lemma saved_count_exact x hd w items n out after :
    payloads (storage w) !! x = Some (hd,Published ListPayload items) ->
    inspect_length limit fault w x = n ->
    (invoke_saved_count x w out after <->
      out = n ∧ after = drain_after x hd w n).
  Proof.
    intros Hrow Hn. have Hrun := saved_count_computes x hd w items n Hrow Hn.
    have Hconvert : convert_scalar limit fault (length_result n) = n.
    { subst n. rewrite /inspect_length. destruct (effective_slot w x) as [k|]; last done.
      destruct k; rewrite /slot_result ?Hrow; first [apply pack_checked|done]. }
    split.
    - intros (raw & k & Hsteps & ->).
      destruct (computes_result _ _ _ _ _ _ _ _ _ Hrun Hsteps)
        as (-> & [= ->]). done.
    - intros [-> ->]. exists (length_result n), (saved_count_steps n). split; first by apply Hrun.
      done.
  Qed.

  (* This profile gives only the designated object an effective
     length method. Its body runs on the primitive sequence layer. *)
  Definition saved_count_model target : runtime_model (sequence_state Id) Id unit hook :=
    RuntimeModel limit (λ _ x, if decide (x = target) then Some tt else None)
      (missing_length base) (λ _, invoke_saved_count) (invoke_callback base)
      (read_payload base) (exception_instance base).

  Theorem saved_count_profile target hd :
    reads_then_clears (saved_count_model target) fault target hd.
  Proof.
    split.
    - intros w items (Hvalid & Hrow & Hslot). exists tt. split.
      + change ((if decide (target = target) then Some tt else None) = Some tt).
        by rewrite decide_True.
      + intros out after.
        change (invoke_saved_count target w out after <->
          out = drain_count limit fault items ∧ after = drain_after target hd w out).
        have Hn := published_number limit fault w target hd ListPayload items StoredLength
          (length items) Hvalid Hrow Hslot eq_refl.
        rewrite (saved_count_exact target hd w items _ _ _ Hrow Hn).
        rewrite /drain_count. split; by intros [-> ->].
    - intros w items y _ Hne. split; last done.
      change ((if decide (y = target) then Some tt else None) = None).
      by rewrite decide_False.
  Qed.
End Program.
