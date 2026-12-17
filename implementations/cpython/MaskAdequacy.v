From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeFraming VectorCount.
From SnakeEyes.CPython Require Import VectorCountCode VectorCount.

(* This helper only receives an integer. Its proof gets the function
   table and no ownership of objects, locals or suspended callers. *)
Theorem mask_safe a σ v raw :
  σ.(st_fntbl) !! a = Some impl__PyVectorcall_NARGS ->
  heap_state_invariant σ.(st_heap) -> val_to_Z v size_t = Some raw ->
  adequate (Λ:=c_lang) NotStuck (invoke_c a [v]) σ (λ r τ,
    τ.(st_fntbl) = σ.(st_fntbl) ∧ r = i2v (nargs raw) ssize_t ∧
    extends_heap σ.(st_heap) τ.(st_heap)).
Proof.
  intros Hlookup Hinv Hv. apply (framed_adequacy nativeΣ); first done.
  intros G. iIntros "Htable".
  iDestruct (native_entry _ _ _ Hlookup with "Htable") as "#Hmask".
  iPoseProof (wp_PyVectorcall_NARGS_word _ _ _ Hv with "Hmask") as "H".
  iApply (wp_wand with "H"). iIntros (r Hr). iPureIntro. by rewrite /i2v Hr.
Qed.

Corollary zero_mask_safe a σ :
  σ.(st_fntbl) !! a = Some impl__PyVectorcall_NARGS ->
  heap_state_invariant σ.(st_heap) ->
  adequate (Λ:=c_lang) NotStuck (invoke_c a [i2v 0 u64]) σ (λ r τ,
    τ.(st_fntbl) = σ.(st_fntbl) ∧ r = i2v 0 i64 ∧ extends_heap σ.(st_heap) τ.(st_heap)).
Proof. intros H Hv. exact (mask_safe a σ _ 0 H Hv (i2v_bool_Some false u64)). Qed.
