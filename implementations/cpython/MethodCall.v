From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import Fields HashSlotCode.

Local Open Scope string_scope.

Record method_calls := MethodCalls {
  method_noargs : loc;
  method_onearg : loc;
  method_call : loc
}.

Definition method_call_body env :=
  impl_call_unbound_noarg (method_onearg env) (method_noargs env).

Definition call_method env (unbound : bool) f p :=
  if unbound then call_pair (method_onearg env) f p else call_ptr (method_noargs env) f.

Definition call_unbound env (u : val) (f p : loc) :=
  Call (Val (method_call env)) [Val u; Val f; Val p].

Section Call.
  Context `{!refinedcG Σ}.

  (* Only the method-descriptor path prepends self. A value produced
     by a getter receives no additional arguments. *)
  Lemma wp_call_unbound_noarg env u unbound f p (Φ : val -> iProp Σ) :
    val_to_Z u i32 = Some (bool_to_Z unbound) ->
    fntbl_entry (method_call env) (method_call_body env) -∗
    WP call_method env unbound f p {{ Φ }} -∗
    WP call_unbound env u f p {{ Φ }}.
  Proof.
    iIntros (Hu) "Hfn Hcall".
    iApply (wp_call (val_of_loc (method_call env)) [u; val_of_loc f; val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [by eapply val_to_Z_length|]. constructor; [apply val_of_loc_n_length|].
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? xs ? Ha Hxs]; subst.
      inversion Hxs as [|b ? ys ? Hb Hys]; subst.
      inversion Hys as [|c ? zs ? Hc Hzs]; subst. inversion Hzs; subst.
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|it_layout i32| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v)%I).
      iSplitL; last first. { iIntros (v) "(Ha & Hb & Hc & Hpost)". by iFrame. }
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Ha Hu with "Ha"). iIntros "Ha".
      iPoseProof (forget_int _ _ _ _ Ha Hu with "Ha") as "Ha".
      iApply (wps_if _ _ _ _ _ _ _ _ Hu). destruct unbound.
      + iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
        rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply (wp_wand with "Hcall"). iIntros (v) "Hpost". iApply wps_return.
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
      + iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
        rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_wand with "Hcall"). iIntros (v) "Hpost". iApply wps_return.
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
  Qed.
End Call.
