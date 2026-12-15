From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Fields Probe Immortal ReleaseCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition decrement_blocks dealloc check (a tmp : loc) :=
  subst_stmt [("op", val_of_loc a); ("remaining", val_of_loc tmp)]
    <$> f_code (impl_Py_DECREF dealloc check).

Local Ltac decrement_jump :=
  iApply wps_goto; [by rewrite /decrement_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Decrement.
  Context `{!refinedcG Σ}.

  (* Only the last mortal reference reaches the deallocator. The callee
     receives the count cell after the zero store. The caller makes no
     further accesses to that object, even on reentrant cleanup. *)
  Definition release_next dealloc p n q (Q : iProp Σ) : iProp Σ :=
    if immortal n then (full_count p n q ={⊤}=∗ Q)%I
    else if decide (n = 1) then
      (full_count p 0 1 -∗ WP call_ptr dealloc p {{ _, Q }})%I
    else (full_count p (n - 1) 1 ={⊤}=∗ Q)%I.

  Definition decrement_post a tmp (Q : iProp Σ) (_ : val) : iProp Σ :=
    (a ↦|void*| ∗ tmp ↦|it_layout ssize_t| ∗ (|={⊤}=> Q))%I.

  Local Lemma wps_mortal dealloc check a tmp p n Q :
    has_layout_loc a void* -> 0 < n <= max_int u32 -> immortal n = false ->
    a ↦ val_of_loc p -∗ tmp ↦|it_layout ssize_t| -∗ full_count p n 1 -∗
    release_next dealloc p n 1 Q -∗
    WPs Goto "#5" {{ decrement_blocks dealloc check a tmp, decrement_post a tmp Q }}.
  Proof.
    iIntros (Ha Hn Hmortal) "Ha Htmp Hcount Hnext".
    decrement_jump. decrement_jump. wps_bind.
    iApply wp_left_operand. iApply (wp_read_count a p n 1 _ Ha with "Ha Hcount").
    iIntros (v Hv) "Ha Hcount". wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 ssize_t) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ n 1 (n - 1)); [done|done|done| |].
    { change (-9223372036854775808 <= n - 1 <= 9223372036854775807).
      change (0 < n <= 4294967295) in Hn. lia. }
    iIntros (r Hr). iNext. have Hnew := val_to_of_Z _ _ _ _ Hr.
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Htmp"); first exact (val_to_Z_length _ _ _ Hnew).
    iIntros (Htmp) "Htmp". wps_bind.
    iApply (wp_int_local _ _ _ _ _ Htmp Hnew with "Htmp"). iIntros "Htmp".
    iApply (wps_write_count a p n _ _ _ _ _ Ha Hnew with "Ha Hcount").
    iIntros "Ha Hcount". wps_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Htmp Hnew with "Htmp"). iIntros "Htmp". wp_bind.
    iApply (wp_cast_int _ _ (i2v 0 ssize_t) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ (n - 1) 0); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    iPoseProof (forget_int _ _ _ _ Htmp Hnew with "Htmp") as "Htmp".
    rewrite /release_next Hmortal. destruct (decide (n = 1)) as [->|Hne].
    - decrement_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local a p Ha) as "#Hread".
      iApply ("Hread" with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hnext Hcount)"). iIntros (ignored) "HQ".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iFrame "Htmp". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iModIntro.
    - rewrite (bool_decide_false (n - 1 = 0)); last lia. decrement_jump. iApply wps_return.
      iFrame "Htmp". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
      by iApply "Hnext".
  Qed.

  Lemma wp_Py_DECREF api dealloc check p n q Q :
    0 < n <= max_int u32 -> (immortal n = false -> q = 1%Qp) ->
    fntbl_entry api (impl_Py_DECREF dealloc check) -∗ tests_immortal check p n q -∗
    full_count p n q -∗ release_next dealloc p n q Q -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros (Hn Hq) "Hfn #Htest Hcount Hnext". iApply wp_fupd.
    iApply (wp_call (val_of_loc api) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "[Htmp _]".
      iExists (decrement_post a tmp Q). iSplitL; last first.
      { iIntros (v) "(Ha & Htmp & HQ)". by iFrame. }
      fold (decrement_blocks dealloc check a tmp). decrement_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_local a p Ha) as "#Hlocal".
      iPoseProof (read_cast with "Hlocal") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply ("Htest" with "Hcount"). iIntros (v Hv) "Hcount".
      iApply wps_if; first exact Hv. destruct (immortal n) eqn:Himmortal.
      + decrement_jump. iApply wps_return. iFrame "Htmp".
        iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
        rewrite /release_next Himmortal. by iApply "Hnext".
      + rewrite (Hq eq_refl).
        by iApply (wps_mortal _ _ _ _ _ _ _ Ha Hn Himmortal with "Ha Htmp Hcount Hnext").
  Qed.

  Lemma wp_decrement_mortal api dealloc check p n Q :
    0 < n <= max_int i32 ->
    fntbl_entry api (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl__Py_IsImmortal -∗ full_count p n 1 -∗
    release_next dealloc p n 1 Q -∗ WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros (Hn) "Hfn Htest Hcount Hnext".
    change (0 < n <= 2147483647) in Hn.
    iApply (wp_Py_DECREF with "Hfn [Htest] Hcount Hnext").
    - change (0 < n <= 4294967295). lia.
    - done.
    - iApply (wp_immortal_signed with "Htest").
      + change (0 <= n <= 4294967295). lia.
      + change (n < 2147483648). lia.
  Qed.

  Lemma wp_decrement_bit api dealloc check p n q Q :
    0 < n <= max_int u32 -> (immortal n = false -> q = 1%Qp) ->
    fntbl_entry api (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ full_count p n q -∗
    release_next dealloc p n q Q -∗ WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros (Hn Hq) "Hfn Htest Hcount Hnext".
    iApply (wp_Py_DECREF _ _ _ _ _ _ _ Hn Hq with "Hfn [Htest] Hcount Hnext").
    iApply (wp_immortal_bit with "Htest"). change (0 <= n <= max_int u32). lia.
  Qed.
End Decrement.
