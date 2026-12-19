From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeAdequacy NativeActivation NativeStackStorage NativeStackAdequacy
  NativeFraming NativeStart.

(* A callback which leaves the native state alone can return through
   an arbitrary suspended stack. Retired stack allocations may remain
   in its history. Every original byte and allocation record survives. *)
Definition keeps_base (base : heap_state) : observation_rule :=
  λ _ τ, extends_heap base τ.(st_heap).

Lemma activation_keeps_base base next σ v :
  heap_state_invariant base ->
  activation base σ.(st_heap) next ->
  next (keeps_base base) v σ.
Proof.
  intros Hinv Hact. apply (pure_soundness (PROP:=iProp nativeΣ)). iApply bupd_elim.
  iMod (initialize_frozen nativeΣ (entry_state σ base) Hinv)
    as (G) "([Hheap Hfn] & Hprev & _)".
  iMod (Hact _ G with "Hheap") as "[Hheap Hnext]".
  iModIntro. iApply ("Hnext" $! (keeps_base base) v with "[Hprev] [$Hheap $Hfn]").
  iIntros (τ) "[Hctx _]". by iApply (observe_frozen with "Hctx Hprev").
Qed.

(* If the innermost callback returns without a C heap operation,
   discharging the pending frees still requires disjoint storage.
   Observe the original allocation after releasing the whole stack. *)
Theorem activation_unchanged base kind p data start next σ v :
  heap_state_invariant base ->
  alloc_new_blocks base kind [p] [data] start ->
  activation start σ.(st_heap) next ->
  next (λ _, bytes_at p data) v σ.
Proof.
  intros Hbase Ha Hstack.
  have Hsafe : adequate (Λ:=c_lang) NotStuck (of_val v) σ (next (λ _, bytes_at p data)).
  { eapply (activation_adequacy nativeΣ); [exact Hbase|exact Ha|exact Hstack|].
    intros G. iIntros "[(Hbytes & _) _] _". iApply wp_value.
    iIntros (τ) "Hctx". by iApply (observe_bytes with "Hctx Hbytes"). }
  by apply (adequate_result _ _ _ _ Hsafe []).
Qed.

Theorem release_unchanged base kind p data start slots σ v :
  heap_state_invariant base ->
  alloc_new_blocks base kind [p] [data] start ->
  stacked start σ.(st_heap) slots ->
  unwinds slots (λ _, bytes_at p data) v σ.
Proof.
  intros Hbase Ha Hstack.
  exact (activation_unchanged _ _ _ _ _ _ _ _ Hbase Ha (stacked_activation _ _ _ Hstack)).
Qed.
