From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionFilter Lookup.

Section Lookup.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable kind : lookup_kind.
  Variable x k : O.
  Local Notation slot := (get model kind x k).
  Local Notation missing := (is_missing model kind).
  Local Notation clear := (clear_missing model).

  Lemma slot_lookup_exact w out after :
    via_slot model kind x k w out after <->
    catch_missing missing clear slot w out after.
  Proof.
    split.
    - intros H. destruct H.
      + by apply capture_found.
      + apply capture_absent. by exists e, pending.
      + by apply capture_error.
    - destruct out as [[value|]|e].
      + rewrite capture_found. by apply Found.
      + rewrite capture_absent. intros (e & mid & Hget & Hmatch & Hclear).
        by eapply MissingError; eassumption.
      + rewrite capture_error. intros [Hget Hmatch]. by apply LookupError.
  Qed.

  Lemma optional_slot w out after :
    direct_lookup model kind w x = None ->
    optional_lookup model kind x k w out after <->
      catch_missing missing clear slot w out after.
  Proof. intros Hslot. rewrite /optional_lookup Hslot. apply slot_lookup_exact. Qed.

  Lemma optional_slot_found w value next :
    direct_lookup model kind w x = None ->
    effect_at slot w (Returned value) next ->
    effect_at (optional_lookup model kind x k) w (Returned (Some value)) next.
  Proof.
    intros Hslot Hraw out after. rewrite (optional_slot _ _ _ Hslot) /catch_missing.
    have Hat : effect_at (optional_result slot) w (Returned (Some value)) next.
    { eapply chain_success_at; first exact Hraw. by intros v final. }
    by rewrite (filter_at _ _ _ _ _ _ _ _ Hat).
  Qed.

  Lemma optional_slot_error w e next :
    direct_lookup model kind w x = None ->
    effect_at slot w (Raised e) next -> missing e = false ->
    effect_at (optional_lookup model kind x k) w (Raised e) next.
  Proof.
    intros Hslot Hraw Hmatch out after. rewrite (optional_slot _ _ _ Hslot) /catch_missing.
    have Hat : effect_at (optional_result slot) w (Raised e) next.
    { by apply chain_error_at. }
    by rewrite (filter_at _ _ _ _ _ _ _ _ Hat) /filter_result Hmatch.
  Qed.

  Lemma optional_slot_missing w e mid next :
    direct_lookup model kind w x = None ->
    effect_at slot w (Raised e) mid -> missing e = true ->
    (forall after, clear e mid after <-> after = next) ->
    effect_at (optional_lookup model kind x k) w (Returned None) next.
  Proof.
    intros Hslot Hraw Hmatch Hclear out after. rewrite (optional_slot _ _ _ Hslot) /catch_missing.
    have Hat : effect_at (optional_result slot) w (Raised e) mid.
    { by apply chain_error_at. }
    by rewrite (filter_at _ _ _ _ _ _ _ _ Hat) /filter_result Hmatch Hclear.
  Qed.
End Lookup.

Section Presence.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable lookup : effect W (option O) E.
  Variable policy : error_policy.
  Local Notation result := (api_result (option O) E).

  Definition finish_presence (out : result) : effect W bool E :=
    match out with
    | Returned (Some value) =>
        fun w final after => final = Returned true /\ discard_value model value w after
    | Returned None => succeed false
    | Raised e => match policy with
        | Propagate => fun w final after => final = Raised e /\ after = w
        | ReportUnraisable =>
            fun w final after => final = Returned false /\ report model e w after
        end
    end.

  Lemma check_optional_exact w out after :
    check_optional model (lookup w) policy out after <->
    exists raw mid, lookup w raw mid /\ finish_presence raw mid out after.
  Proof.
    split.
    - intros H. destruct H.
      + by exists (Returned (Some value)), mid.
      + by exists (Returned None), after.
      + exists (Raised e), after. split; first done. by rewrite /finish_presence H.
      + exists (Raised e), mid. split; first done. by rewrite /finish_presence H.
    - intros ([[value|]|e] & mid & Hlookup & Hfinish).
      + destruct Hfinish as [-> Hdrop]. by eapply Present; eassumption.
      + destruct Hfinish as [-> ->]. by apply Absent.
      + rewrite /finish_presence in Hfinish. destruct policy.
        * destruct Hfinish as [-> ->]. by apply Propagated.
        * destruct Hfinish as [-> Hreport]. by eapply Reported; eauto.
  Qed.

  Lemma check_optional_at w raw mid out after :
    effect_at lookup w raw mid ->
    check_optional model (lookup w) policy out after <-> finish_presence raw mid out after.
  Proof.
    intros Hat. rewrite check_optional_exact. split.
    - intros (r & first & Hread & Hnext). by apply Hat in Hread as [-> ->].
    - intros Hnext. exists raw, mid. split; last done. by apply Hat.
  Qed.
End Presence.
