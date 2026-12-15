From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack PointerArray VectorArray VectorCount.
From SnakeEyes.CPython Require Import Thread VectorFields VectorDispatchFrame VectorExport.
From SnakeEyes.Examples.VectorCall Require Import Code.

(* A one-argument caller lends the second-stage dispatcher a read share
   of one value. For a known callback that does not touch args[-1], the
   caller can keep any scratch permission, regardless of the high bit. *)
Section Source.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable env : vector_symbols.
  Variable t : loc.

  Definition single_source (api : loc) (offset : bool) : iProp Σ :=
    (∀ p q w (Φ : val -> iProp Σ), runtime w None -∗
       (∀ args raw, ⌜val_to_Z raw u64 = Some (encode_count 1 offset)⌝ -∗
         pointer_array args (1/2) [q] -∗ runtime w None -∗
         WP vector_invoke (vc_dispatch env) t p args raw NULL_loc {{ v,
           pointer_array args (1/2) [q] ∗ Φ v }}) -∗
       WP call_pair api p q {{ Φ }})%I.

  Lemma client_single_source client api :
    fntbl_entry client (impl_client_one api) -∗
    fntbl_entry api (vector_body env) -∗ thread_get runtime (vc_get env) t -∗
    single_source client false.
  Proof.
    iIntros "Hclient Hapi Hget". iIntros (p q w Φ) "Hw Hcall".
    iApply (wp_pair with "Hclient"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /AddrOf /LValue /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply (wp_cast_int _ _ (i2v 1 size_t) 1); [done|done|]. iNext. iApply @wp_value.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (loan_array b (1/2) [q] ltac:(done) with "[Hb]") as "[Harray Hrestore]".
    { by simpl; iFrame. }
    iApply (wp_vector_setup runtime env t api p b (i2v 1 size_t) 1 NULL_loc w _
      ltac:(done) with "Hapi Hget Hw").
    iIntros "Hw".
    iPoseProof ("Hcall" $! b (i2v 1 size_t) with "[] Harray Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (r) "[Harray Hpost]".
    iDestruct ("Hrestore" with "Harray") as "(_ & Hb & _)".
    iApply wps_return. iFrame "Ha Hpost". by iApply (forget_pointer with "Hb").
  Qed.
End Source.
