From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Memory Floating AsciiConversion
  DoubleText DoubleConversion.
From SnakeEyes.CAPI Require Import Unary Binary Forward Stack Reference Binding Memory Floating
  AsciiConversion DoubleConversion.
From SnakeEyes.Examples.DoubleConversion Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E D : Type}.
  Variable m : conversion W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable errno : Z -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable decode : val -> option D.
  Let fm := floats m.
  Let read := parse_api m runtime errno receiver decode.

  Lemma wp_parse client api :
    fntbl_entry client (impl_client_parse api) -∗ read api -∗ read client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p a h input exc old w Hvalid) "Hp Ha Hh Herr Hw".
    iPoseProof ("Hapi" $! p a h input exc old w with "[//] Hp Ha Hh Herr Hw") as "H".
    iApply (wp_forward [("input", PtrOp); ("end", PtrOp); ("overflow", PtrOp)]
      client api [val_of_loc p.1; val_of_loc (default NULL_loc a); val_of_loc h]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  (* Even an allocation failure or an invalid prefix initializes the
     pointer. Reading a byte there may read the original terminator. *)
  Lemma wp_delimiter client api p s old w :
    fntbl_entry client (impl_client_delimiter api) -∗ read api -∗
    name p s -∗ errno old -∗ runtime w None -∗
    WP call_ptr client p.1 {{ v, name p s ∗ ∃ out pos final after,
      ⌜parse m true None s w out pos after ∧ val_to_Z v u8 = Some (delimiter s pos)⌝ ∗
      errno final ∗ runtime after (pending out) }}.
  Proof.
    iIntros "Hfn Hapi Hp Herr Hw".
    iApply (wp_one_local "receiver" "end" with "Hfn"); [done|done|done|].
    iIntros (a local Ha) "Ha Hlocal".
    iApply wps_goto. { rewrite /local_blocks lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /LValue /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply @wp_value. iApply @wp_value.
    iPoseProof (wp_cursor m runtime errno receiver decode api p local s old w
      with "Hapi Hp Hlocal Herr Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out pos final after Hv [Hparse Hpos]) "(Hp & [%Hlocal Hlocal] & Herr & Hw)".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. wp_bind.
    iApply (wp_ptr_local _ _ _ Hlocal with "Hlocal"). iIntros "Hlocal". wp_bind.
    iApply (wp_cast_loc _ _ (p.1 +ₗ pos)); first apply val_to_of_loc. iNext.
    iDestruct (name_byte _ _ _ Hpos with "Hp") as (b Hb) "[Hb Hback]".
    iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hb".
    have Hbyte : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    rewrite (mem_cast_id_int _ _ _ Hbyte). iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hlocal"; first by iApply (forget_pointer with "Hlocal").
    iSplitL "Hb Hback"; first by iApply "Hback".
    iExists out, pos, final, after. iFrame. by rewrite Hbyte Hb.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Let print := format_api m runtime errno decode token.
  Let extract := extract_spec fm runtime receiver decode FloatValue.

  Lemma wp_format client get api h a p x d r prev old w :
    float_payload fm w x = Some d -> arguments a r -> supported r ->
    fntbl_entry client (impl_client_format get api) -∗ extract get -∗ print api -∗
    receiver h x -∗ classifier p prev None -∗ errno old -∗ runtime w None -∗
    WP format_call client (val_of_loc h) a p {{ z, receiver h x ∗
      ∃ out written final after, ⌜format m r d w out written after⌝ ∗
        output token z (result_text out) ∗ classifier p prev written ∗
        errno final ∗ runtime after (pending out) }}.
  Proof.
    iIntros (Hx Hargs Hr) "Hfn Hget #Hapi Hh Hp Herr Hw".
    destruct Hargs as (Hcode & Hprecision & Hflags).
    iApply (wp_call (val_of_loc client)
      [val_of_loc h;a.1.1;a.1.2;a.2;val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hcode).
      constructor; first exact (val_to_Z_length _ _ _ Hprecision).
      constructor; first exact (val_to_Z_length _ _ _ Hflags).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hparams Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|arg ? t1 ? Harg H1]; subst.
      inversion H1 as [|c ? t2 ? Hc H2]; subst.
      inversion H2 as [|n ? t3 ? Hn H3]; subst.
      inversion H3 as [|f ? t4 ? Hf H4]; subst.
      inversion H4 as [|q ? t5 ? Hq H5]; subst. inversion H5; subst.
      simpl. iDestruct "Hparams" as "(Harg & Hc & Hn & Hf & Hq & _)".
      iExists (λ z, (arg ↦|void*| ∗ c ↦|it_layout u8| ∗ n ↦|it_layout i32| ∗
        f ↦|it_layout i32| ∗ q ↦|void*| ∗ receiver h x ∗
        ∃ out written final after, ⌜format m r d w out written after⌝ ∗
          output token z (result_text out) ∗ classifier p prev written ∗
          errno final ∗ runtime after (pending out))%I).
      iSplitL; last first.
      { iIntros (z) "(Harg & Hc & Hn & Hf & Hq & Hh & H)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_call_pointer _ _ _ _ Harg with "Harg"). iIntros "Harg".
      iPoseProof (wp_payload m runtime receiver decode get h x d w Hx with "Hget Hh Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hh & Hw)".
      iApply (wp_int_local _ _ _ _ _ Hc Hcode with "Hc"). iIntros "Hc".
      iApply (wp_int_local _ _ _ _ _ Hn Hprecision with "Hn"). iIntros "Hn".
      iApply (wp_int_local _ _ _ _ _ Hf Hflags with "Hf"). iIntros "Hf".
      iApply (wp_ptr_local _ _ _ Hq with "Hq"). iIntros "Hq".
      iPoseProof ("Hapi" $! v a p d r prev old w with "[] Hp Herr Hw") as "H"; first done.
      iApply (wp_wand with "H"). iIntros (z) "H". iApply wps_return.
      iFrame "Hh H". iSplitL "Harg"; first by iApply (forget_pointer with "Harg").
      iSplitL "Hc"; first by iApply (forget_int _ _ _ _ Hc Hcode with "Hc").
      iSplitL "Hn"; first by iApply (forget_int _ _ _ _ Hn Hprecision with "Hn").
      iSplitL "Hf"; first by iApply (forget_int _ _ _ _ Hf Hflags with "Hf").
      by iApply (forget_pointer with "Hq").
  Qed.

  Lemma wp_classify client get free api h p x d prev old w :
    float_payload fm w x = Some d ->
    fntbl_entry client (impl_client_classify get free api) -∗
    extract get -∗ free_api token MemDomain free -∗ print api -∗
    receiver h x -∗ classifier p prev None -∗ errno old -∗ runtime w None -∗
    WP call_pair client h p {{ _, receiver h x ∗
      classification_post m runtime errno p d prev w }}.
  Proof.
    iIntros (Hx) "Hfn Hget Hfree Hapi Hh Hp Herr Hw".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_payload m runtime receiver decode get h x d w Hx with "Hget Hh Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hh & Hw)".
    iApply (wp_cast_int _ _ (i2v 114 u8) 114); [done|done|]. iNext.
    iApply @wp_value. iApply @wp_value.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (wp_classification m runtime errno decode token api free v p d prev old w Hv
      with "Hapi Hfree Hp Herr Hw") as "H".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iApply (wp_wand with "H"). iIntros (ignored) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. iFrame "Hh H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
