From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Stack Reference ObjectCall VectorCount VectorCall.
From SnakeEyes.CPython Require Import Thread VectorCallCode VectorFields VectorDispatchFrame VectorBridge.

Local Open Scope string_scope.

Definition va_params name :=
  [(name, void*); ("args", void*); ("nargsf", it_layout u64); ("kwnames", void*)].

Definition va_blocks fn f ls :=
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1)
    (val_of_loc <$> ([va_obj f; va_array f; va_count f; va_names f] ++ ls)%list)) <$> f_code fn.

Ltac va_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition va_locals fn ls : iProp Σ :=
    ([∗ list] l; field ∈ ls; f_local_vars fn, l ↦|field.2|)%I.

  Definition va_post fn f ls (Φ : val -> iProp Σ) v : iProp Σ :=
    (va_space f ∗ va_locals fn ls ∗ Φ v)%I.

  Lemma wp_va_frame name fn api p args v raw names (Φ : val -> iProp Σ) :
    f_args fn = va_params name -> f_init fn = "#0" ->
    val_to_Z v u64 = Some raw ->
    fntbl_entry api fn -∗
    (∀ f ls, ⌜va_layout f⌝ -∗ va_args f p args v names -∗ va_locals fn ls -∗
      WPs Goto "#0" {{ va_blocks fn f ls, va_post fn f ls Φ }}) -∗
    WP vector_public api p args v names {{ Φ }}.
  Proof.
    iIntros (Hargs Hinit Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc args; v; val_of_loc names] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. do 2 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. rewrite Hinit. iIntros (params ls Hlayout) "Hargs Hlocals".
      rewrite Hargs in Hlayout.
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst. inversion Hdx; subst.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
      set f := VectorArgsFrame a b c d.
      iExists (va_post fn f ls Φ). iSplitL.
      + iApply ("Hbody" $! f ls with "[] [$Ha $Hb $Hc $Hd] Hlocals"). iPureIntro. by repeat split.
      + iIntros (r) "((Ha & Hb & Hc & Hd) & Hl & Hpost)". rewrite Hargs. simpl. by iFrame.
  Qed.
End Frame.

Section Public.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t : loc.

  Definition vector_body := impl_PyObject_Vectorcall (vc_dispatch env) (vc_get env).

  Lemma wp_vector_setup api p args v raw names w (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some raw ->
    fntbl_entry api vector_body -∗ thread_get runtime (vc_get env) t -∗ runtime w None -∗
    (runtime w None -∗ WP vector_invoke (vc_dispatch env) t p args v names {{ Φ }}) -∗
    WP vector_public api p args v names {{ Φ }}.
  Proof.
    iIntros (Hv) "Hapi Hget Hw Hdispatch".
    iApply (wp_va_frame "callable" vector_body _ _ _ _ _ _ _ ltac:(done) ltac:(done) Hv with "Hapi").
    iIntros (frame ls Hl) "Hlocals Hls".
    iDestruct (big_sepL2_length with "Hls") as %Hlen.
    destruct ls as [|tls [|? ?]]; try discriminate. iDestruct "Hls" as "[Ht _]".
    va_jump. iApply (wps_get_thread with "Hget Hw Ht"). iIntros (Ht) "Ht Hw".
    have [Ho [Ha [Hn Hk]]] := Hl.
    iDestruct "Hlocals" as "(Ho & Ha & Hn & Hk)".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (va_forget _ p args _ _ names Hl Hv
      with "[$Ho $Ha $Hn $Hk]") as "Hlocals".
    iApply (wp_wand with "(Hdispatch Hw)"). iIntros (r) "Hpost".
    iApply wps_return. rewrite /va_post /va_locals /=. by iFrame.
  Qed.

  Theorem wp_PyObject_Vectorcall api :
    fntbl_entry api vector_body -∗ thread_get runtime (vc_get env) t -∗
    vector_tstate_spec m runtime receiver owned address t (vc_dispatch env) -∗
    vector_api m runtime receiver owned address FunctionEntry api.
  Proof.
    iIntros "#Hapi #Hget #Hcall !>" (p fr f names a w Hready) "Hp Hargs Hw".
    iAssert (⌜framed_count fr (Z.of_nat (positional_count a))⌝)%I as %[_ Hv].
    { iDestruct "Hargs" as "[%Hframe _]". by iPureIntro; apply Hframe. }
    rewrite -object_resources_equiv.
    iApply (wp_vector_setup _ _ _ _ _ _ _ _ Hv with "Hapi Hget Hw").
    iIntros "Hw". iPoseProof ("Hcall" $! p fr f names a w with "[] Hp Hargs Hw") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (r) "($ & $ & $)".
  Qed.
End Public.
