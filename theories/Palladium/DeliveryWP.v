From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants ExceptionDelivery.
From SnakeEyes.Palladium Require Import Language Execution SequentialWP StackWP ParticipantWP.

Section Delivery.
  Context {W Id E Frame Native C K A B Task : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame C K.
  Variable native : participant W Id E (option Native) A B.
  Variable d : delivery W E Task.
  Local Notation wrapped := (delivering d python).
  Local Notation p := (mixed choose wrapped native).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state W E)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W:=W) (Id:=E) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation resume c ks := (Executing (inl (inl c)) ks).
  Local Notation publish c e t ks := (Executing (inl (inr (c,e,t))) ks).

  (* Use the ordinary participant's step rules up to the point
     where a new pending exception must be delivered. *)
  Lemma wp_delivery_source c ks σ Φ :
    (∃ act after, move python c σ act after) ->
    token σ -∗
    (∀ act after, ⌜move python c σ act after⌝ -∗
      let op := prepare_delivery d σ.2 act in
      token (after,indicator op) ==∗ wp (transfer (map_command inl inl op) ks) Φ) -∗
    wp (resume c ks) Φ.
  Proof.
    iIntros ((act & u & Hmove)) "Ht H".
    iApply (wp_python_step choose wrapped native δ _ _ σ with "Ht").
    { exists (prepare_delivery d σ.2 act),u. by exists act. }
    iIntros (op v (cmd & Hcmd & ->)) "Ht". by iApply ("H" $! cmd v with "[//] Ht").
  Qed.

  (* Delivery consumes real stack steps. Only its final step
     reinstates the pending indicator and resumes the producer.
     The postcondition can retain arbitrary linear resources. *)
  Lemma wp_delivery c e t w ks post Φ :
    delivery_safe d t w post ->
    token (w,None) -∗
    (∀ u, ⌜post u⌝ -∗ token (u,Some e) -∗ wp (resume c ks) Φ) -∗
    wp (publish c e t ks) Φ.
  Proof.
    iIntros ((inv & Hinit & Hi)) "Ht Hk". iLöb as "IH" forall (t w Hinit).
    destruct (Hi _ _ Hinit) as [(next & u & Hstep) Hall].
    iApply (sequential_lift_later (stack_sequence p) δ _ (w,None) with "Ht").
    { do 2 eexists. eapply BodyStep.
      exists (finish_delivery c e next). split; last done. split; first done. by exists next. }
    iNext. iIntros (q s H) "Ht".
    apply executing_step in H as
      (act & after & (op & [_ (next' & Hmove & ->)] & ->) & -> & ->).
    iModIntro. specialize (Hall _ _ Hmove). destruct next' as [t'|].
    - by iApply ("IH" $! t' after Hall with "Ht Hk").
    - by iApply ("Hk" with "[//] Ht").
  Qed.
End Delivery.
