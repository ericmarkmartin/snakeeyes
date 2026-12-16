From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeAdequacy NativeStackStorage NativeStackAdequacy.

(* If the innermost callback returns without a C heap operation,
   discharging the pending frees still requires disjoint storage.
   Observe the original allocation after releasing the whole stack. *)
Theorem release_unchanged base kind p data start slots σ v :
  heap_state_invariant base ->
  alloc_new_blocks base kind [p] [data] start ->
  stacked start σ.(st_heap) slots ->
  unwinds slots (λ _, bytes_at p data) v σ.
Proof.
  intros Hbase Ha Hstack.
  have Hsafe : adequate (Λ:=c_lang) NotStuck (of_val v) σ
      (unwinds slots (λ _, bytes_at p data)).
  { eapply (stacked_adequacy nativeΣ); [exact Hbase|exact Ha|exact Hstack|].
    intros G. iIntros "[(Hbytes & _) _] _". iApply wp_value.
    iIntros (τ) "Hctx". by iApply (observe_bytes with "Hctx Hbytes"). }
  by apply (adequate_result _ _ _ _ Hsafe []).
Qed.
