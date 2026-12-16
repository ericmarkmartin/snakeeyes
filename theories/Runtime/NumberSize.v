From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionFilter
  Conversion IntegerWidths Integral IndexedInteger.
Local Open Scope Z_scope.

(* The exception inspected immediately after conversion may differ
   from the one the reporter tried to construct. A model can include
   its class at inspection time in the error observation. Formatting
   a replacement also sees the original item, in the current world. *)
Record overflow_policy (W O E : Type) := OverflowPolicy {
  is_overflow : E -> bool;
  clear_overflow : E -> W -> W -> Prop;
  replace_error : O -> O -> W -> E -> W -> Prop
}.
Arguments OverflowPolicy {W O E} _ _ _.
Arguments is_overflow {W O E} _.
Arguments clear_overflow {W O E} _.
Arguments replace_error {W O E} _.

Section NumberSize.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Local Notation report := (raise_integer (base m) OutsideRange).
  Local Notation inspect := (is_overflow policy).
  Local Notation clear := (clear_overflow policy).
  Local Notation replace := (replace_error policy).
  Implicit Types (item cls tmp : O) (err : option O) (n : Z) (w mid ready after : W)
    (out : api_result Z E) (e : E).

  Definition read_index n := catch_missing inspect clear (read_size m n).

  Definition recover item err n (value : option Z) : effect W Z E :=
    match value, err with
    | Some v, _ => succeed v
    | None, None => succeed (clip_index long_max n)
    | None, Some cls => reject (replace cls item)
    end.

  Definition convert_index item err n := chain (read_index n) (recover item err n).

  Definition finish item err (answer : O * Z) :=
    cleanup (release m) answer.1 (convert_index item err answer.2).

  (* Only the read of a successfully acquired integer can clip or
     replace an overflow. The temporary root survives the entire
     recovery path and is released with the final error pending. *)
  Definition number_size item err := chain (index m item) (finish item err).

  Definition cleared w e ready :=
    exists mid, report w e mid /\ inspect e = true /\ clear e mid ready.

  Definition retained w e after := report w e after /\ inspect e = false.

  Definition large_result item err n w out after :=
    (exists e, out = Raised e /\ retained w e after) \/
    (exists e ready, cleared w e ready /\ recover item err n None ready out after).

  Lemma read_success n w value after :
    read_index n w (Returned (Some value)) after <->
    in_field true 64 n /\ value = n /\ after = w.
  Proof.
    rewrite /read_index capture_found read_size_checked. apply range_returned.
  Qed.

  Lemma read_overflow n w ready :
    read_index n w (Returned None) ready <->
    ~in_field true 64 n /\ exists e, cleared w e ready.
  Proof.
    rewrite /read_index capture_absent read_size_checked. split.
    - intros (e & mid & Hr & Hyes & Hclear).
      apply range_raised in Hr as [Hn Hr].
      split; first done. by exists e, mid.
    - intros [Hn (e & mid & Hr & Hyes & Hclear)].
      exists e, mid. split; last done. by apply range_raised.
  Qed.

  Lemma read_failure n w e after :
    read_index n w (Raised e) after <->
    ~in_field true 64 n /\ retained w e after.
  Proof.
    rewrite /read_index capture_error read_size_checked range_raised /retained. tauto.
  Qed.

  Lemma small n item err w out after :
    in_field true 64 n ->
    convert_index item err n w out after <-> out = Returned n /\ after = w.
  Proof.
    intros Hfit. split.
    - intros ([[v|]|e] & mid & Hread & Hthen).
      + by apply read_success in Hread as [_ [-> ->]].
      + apply read_overflow in Hread as [Hbad _]. contradiction.
      + apply read_failure in Hread as [Hbad _]. contradiction.
    - intros [-> ->]. exists (Returned (Some n)), w. split; last done. by apply read_success.
  Qed.

  Lemma large n item err w out after :
    ~in_field true 64 n ->
    convert_index item err n w out after <-> large_result item err n w out after.
  Proof.
    intros Hbad. split.
    - intros ([[v|]|e] & mid & Hread & Hthen).
      + apply read_success in Hread as [Hfit _]. contradiction.
      + apply read_overflow in Hread as [_ [e Hclear]]. right. by exists e, mid.
      + apply read_failure in Hread as [_ Hkeep]. destruct Hthen as [-> ->]. left. by exists e.
    - intros [(e & -> & Hkeep)|(e & ready & Hclear & Hthen)].
      + exists (Raised e), after. split; last done. by apply read_failure.
      + exists (Returned None), ready. split; last done. apply read_overflow.
        split; first done. by exists e.
  Qed.

  Lemma index_failure item err w e after :
    effect_at (index m item) w (Raised e) after ->
    effect_at (number_size item err) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma acquired item err tmp n w mid out after :
    effect_at (index m item) w (Returned (tmp,n)) mid ->
    number_size item err w out after <->
    cleanup (release m) tmp (convert_index item err n) mid out after.
  Proof. intros Hi. exact (chain_at _ (finish item err) _ _ _ Hi out after). Qed.

  Lemma small_exact item err tmp n w mid after :
    effect_at (index m item) w (Returned (tmp,n)) mid ->
    in_field true 64 n ->
    (forall last, release m tmp None mid last <-> last = after) ->
    effect_at (number_size item err) w (Returned n) after.
  Proof.
    intros Hi Hfit Hd. eapply chain_success_at; first exact Hi.
    apply (cleanup_at _ _ _ _ _ mid); last done.
    intros out next. by apply small.
  Qed.

  Definition reports_at w e mid :=
    forall raised last, report w raised last <-> raised = e /\ last = mid.

  Lemma matched_at n w e mid ready :
    ~in_field true 64 n -> reports_at w e mid -> inspect e = true ->
    (forall last, clear e mid last <-> last = ready) ->
    effect_at (read_index n) w (Returned None) ready.
  Proof.
    intros Hbad Hr Hmatch Hclear [[v|]|other] last.
    - rewrite read_success. split; [intros [Hn _]; contradiction|intros [H _]; discriminate].
    - rewrite read_overflow. split.
      + intros [_ (err & u & Hreport & _ & Hdrop)].
        apply Hr in Hreport as [-> ->]. by apply Hclear in Hdrop.
      + intros [_ ->]. split; first done. exists e, mid.
        split; first by apply Hr. split; first done. by apply Hclear.
    - rewrite read_failure. split; last by intros [H _].
      intros [_ [Hreport Hother]]. apply Hr in Hreport as [-> _]. congruence.
  Qed.

  Lemma unmatched_at n w e mid :
    ~in_field true 64 n -> reports_at w e mid -> inspect e = false ->
    effect_at (read_index n) w (Raised e) mid.
  Proof.
    intros Hbad Hr Hmatch [[v|]|other] last.
    - rewrite read_success. split; [intros [Hn _]; contradiction|intros [H _]; discriminate].
    - rewrite read_overflow. split; last by intros [H _].
      intros [_ (err & u & Hreport & Hother & _)].
      apply Hr in Hreport as [-> _]. congruence.
    - rewrite read_failure /retained (Hr other last).
      split; [by intros [_ [[-> ->] _]]|by intros [[= ->] ->]].
  Qed.

  Lemma recover_exact item err tmp n w mid ready out final after :
    effect_at (index m item) w (Returned (tmp,n)) mid ->
    effect_at (read_index n) mid (Returned None) ready ->
    effect_at (recover item err n None) ready out final ->
    (forall last, release m tmp (pending out) final last <-> last = after) ->
    effect_at (number_size item err) w out after.
  Proof.
    intros Hi Hread Hrecover Hd. eapply chain_success_at; first exact Hi.
    apply (cleanup_at _ _ _ _ _ final); last done.
    exact (chain_success_at _ (recover item err n) _ _ _ _ _ Hread Hrecover).
  Qed.

  Lemma keep_exact item err tmp n w mid e ready after :
    effect_at (index m item) w (Returned (tmp,n)) mid ->
    effect_at (read_index n) mid (Raised e) ready ->
    (forall last, release m tmp (Some e) ready last <-> last = after) ->
    effect_at (number_size item err) w (Raised e) after.
  Proof.
    intros Hi Hread Hd. eapply chain_success_at; first exact Hi.
    apply (cleanup_at _ _ _ _ _ ready); last done. by apply chain_error_at.
  Qed.
End NumberSize.
