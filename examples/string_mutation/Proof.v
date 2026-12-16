From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringMutation.
From SnakeEyes.Iris Require Import Contract ReuseInput.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Forward Reference Text StringMutation.
From SnakeEyes.CAPI Require Import Stack Branch BufferLayout BufferAccess.
From SnakeEyes.Examples.StringMutation Require Import Code Prefix Fill FillApi RewriteSlot
  History HistoryEffect.

Definition append_client kind mode :=
  match kind, mode with
  | Unicode, Keep => impl_client_append
  | Unicode, Consume => impl_client_append_del
  | ByteSequence, Keep => impl_client_concat
  | ByteSequence, Consume => impl_client_concat_del
  end.

Definition resize_client kind :=
  match kind with Characters => impl_client_resize | MutableBytes => impl_client_array_resize end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable building : storage -> loc -> O -> cells -> iProp Σ.

  Lemma wp_append kind mode client api :
    fntbl_entry client (append_client kind mode api) -∗
    append_api model runtime receiver owned_ref kind mode api -∗
    append_api model runtime receiver owned_ref kind mode client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q left right w err Hok) "Hp Hq Hw".
    have Hbody : append_client kind mode api = impl_client_append api by destruct kind, mode; done.
    rewrite Hbody. iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc p; val_of_loc q] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hp Hq Hw").
  Qed.

  (* Retain the right operand before handing a strong reference to
     AppendAndDel. The caller gets its original operand back on both paths. *)
  Lemma wp_append_copy client add retain p q x y a b w :
    payload (strings (codecs model)) w x = Some a ->
    payload (strings (codecs model)) w y = Some b ->
    fntbl_entry client (impl_client_append_copy add retain) -∗
    append_api model runtime receiver owned_ref Unicode Consume add -∗
    newref_spec runtime receiver owned_ref retain -∗
    strong_slot owned_ref p (Some x) -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_pair client p q {{ _, live_argument receiver q (Some y) ∗ ∃ result next after,
      strong_slot owned_ref p result ∗ runtime after next ∗
      ⌜append model (max_int ssize_t) Unicode Consume (Some x) (Some y) w None result next after⌝ ∗
      ⌜match result with
       | Some z => next = None /\ string_view (strings (codecs model)) after z (a ++ b)
       | None => is_Some next
       end⌝ }}.
  Proof.
    iIntros (Hx Hy) "Hfn #Hadd #Hretain Hp Hq Hw".
    iApply (wp_pair with "Hfn"). iIntros (first second blocks Hfirst Hsecond) "Hfirst Hsecond".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hfirst");
      [by right|apply val_to_of_loc|exact Hfirst|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hfirst". rewrite mem_cast_id_loc.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hsecond");
      [by right|apply val_to_of_loc|exact Hsecond|apply val_of_loc_n_length|].
    iNext. iIntros (st') "Hsecond". rewrite mem_cast_id_loc.
    iApply (wp_wand with "(Hretain Hq Hw)"). iIntros (v) "(%Hv & Hq & Href & Hw)".
    iDestruct "Hq" as "[%Hnz Hq]".
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iPoseProof ("Hadd" $! p q (Some x) (Some y) w None with "[] Hp Href Hw") as "Hcall";
      first by auto.
    iApply (wp_wand with "Hcall"). iIntros (ignored) "[_ H]".
    iDestruct "H" as (result next after H) "[Hp Hw]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iSplitL "Hfirst". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hsecond". { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hq". { by iFrame. } iExists result, next, after. iFrame. iSplit; first done.
    iPureIntro. destruct result as [z|].
    - eapply appended_text; eassumption.
    - eapply append_failed. exact H.
  Qed.

  Lemma wp_intern client api :
    fntbl_entry client (impl_client_intern api) -∗
    intern_api model runtime owned_ref api -∗ intern_api model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x s w Hx) "Hp Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_concat client api :
    fntbl_entry client (impl_client_array_concat api) -∗
    concat_api model runtime receiver owned_ref api -∗
    concat_api model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([p q] args w) "Ha Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Ha Hw").
  Qed.

  Lemma wp_array_history client api drop p q x y w :
    fntbl_entry client (impl_client_array_history api drop) -∗
    concat_api model runtime receiver owned_ref api -∗
    decref_spec runtime owned_ref (release model) drop -∗ owned_test owned_ref wp_if_precond -∗
    receiver p x -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    WP call_pair client p q {{ history_post model runtime receiver owned_ref p q x y w }}.
  Proof.
    iIntros "Hclient Hapi Hdrop Htest Hp Hp' Hq Hw".
    iApply (wp_history_steps with "Hclient").
    by iApply (run_history with "Hapi Hdrop Htest Hp Hp' Hq Hw").
  Qed.

  Lemma wp_resize kind client api :
    fntbl_entry client (resize_client kind api) -∗
    resize_api model runtime owned_ref building kind api -∗
    resize_api model runtime owned_ref building kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v x old n w Hi Hn Hx) "Hp Hw".
    have Hbody : resize_client kind api = impl_client_resize api by destruct kind; done.
    rewrite Hbody. iApply (wp_forward_int ssize_t _ _ _ _ n with "Hfn"); first done.
    iApply ("Hapi" with "[//] [//] [//] Hp Hw").
  Qed.

  Lemma wp_write client api :
    fntbl_entry client (impl_client_write api) -∗ write_api model runtime owned_ref building api -∗
    write_api model runtime owned_ref building client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v c x old i ch w Hi Hc Hx) "Hp Hw".
    iPoseProof ("Hapi" $! p v c x old i ch w with "[//] [//] [//] Hp Hw") as "Hcall".
    unfold size_value in Hi. unfold code_value in Hc.
    iApply (wp_forward [("receiver", PtrOp); ("index", IntOp ssize_t); ("ch", IntOp u32)]
      client api [val_of_loc p; v; c] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_client_fill_read client read write p nv jv cv x old index ch w :
    size_value nv (Z.of_nat (length old)) -> size_value jv index -> code_value cv ch ->
    storage_view model Characters w x old ->
    fntbl_entry client (impl_client_fill_read read write) -∗
    write_api model runtime owned_ref building write -∗
    read_spec (strings (codecs model)) runtime owned_ref read -∗
    storage_ref owned_ref building Characters p x old -∗ runtime w None -∗
    WP fill_read client p nv jv cv {{
      fill_result model runtime owned_ref building p x old ch index w }}.
  Proof.
    iIntros (Hn Hj Hch Hview) "Hfn Hwrite Hread Hp Hw".
    iApply (wp_fill_read _ _ _ _ _ _ _ _ _ _
      (filling model runtime owned_ref building p x old ch w) _ Hn Hj Hch
      with "Hfn [Hwrite] [Hp Hw] [Hread]").
    - by iApply (fill_from_write model runtime owned_ref building write p cv x old ch index w Hch
        with "Hwrite").
    - iExists w. rewrite fill_start. iFrame. iPureIntro. split; [constructor|done].
    - rewrite Z.max_r; last lia. iIntros "Hfill".
      by iApply (read_filled model runtime owned_ref building read p jv x old ch index w Hj
        with "Hread Hfill").
  Qed.

  Theorem wp_client_fill_success client read write p nv jv cv x old index ch w :
    size_value nv (Z.of_nat (length old)) -> size_value jv index -> code_value cv ch ->
    storage_view model Characters w x old -> permitted model x old ch w ->
    0 ≤ index < Z.of_nat (length old) ->
    fntbl_entry client (impl_client_fill_read read write) -∗
    write_api model runtime owned_ref building write -∗
    read_spec (strings (codecs model)) runtime owned_ref read -∗
    storage_ref owned_ref building Characters p x old -∗ runtime w None -∗
    WP fill_read client p nv jv cv {{ v,
      ∃ after, ⌜filled model x old ch w (Z.of_nat (length old)) after ∧
                 string_view (strings (codecs model)) after x (replicate (length old) ch) ∧
                 val_to_Z v u32 = Some ch⌝ ∗ owned_ref p x ∗ runtime after None }}.
  Proof.
    iIntros (Hn Hj Hch Hview Hok Hindex) "Hfn Hwrite Hread Hp Hw".
    iPoseProof (wp_client_fill_read _ _ _ _ _ _ _ _ _ _ _ _ Hn Hj Hch Hview
      with "Hfn Hwrite Hread Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    by iApply (fill_success model runtime owned_ref building p x old ch index w v Hindex Hok with "Hv").
  Qed.
End Clients.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Rewrite.
  Context `{!refinedcG Σ}.

  (* The raw address belongs to the target stored in this proxy.
     Restore the entire tail before forwarding the request. *)
  Lemma wp_client_rewrite_buffer api view get h target p v flags data old tail (Φ : val -> iProp Σ) :
    int_value v flags -> fntbl_entry api (impl_client_rewrite_buffer view get) -∗
    proxy_target h target -∗
    WP call_ptr view target {{ r, ⌜r = val_of_loc data⌝ ∗
      data ↦ (MByte old None :: tail) ∗
      (data ↦ (MByte rewritten None :: tail) -∗ WP get_call get (target,p,v) {{ Φ }}) }} -∗
    WP get_call api (h,p,v) {{ r, proxy_target h target ∗ Φ r }}.
  Proof.
    iIntros (Hv) "Hapi Htarget Hview".
    iApply (wp_proxy_frame _ _ _ _ _ _ _ _ Hv with "Hapi").
    iIntros (a b c d (Ha & Hb & Hc)) "Ha Hb Hc Hd".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_proxy_target _ _ _ _ Ha with "Ha Htarget"). iIntros "Ha Htarget".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind.
    iApply (wp_cast_int _ _ (i2v 65 u8) 65); [done|done|]. iNext.
    wps_bind. iApply wp_operand.
    iApply (wp_call_pointer _ _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_wand with "Hview"). iIntros (r) "(-> & Hbytes & Hnext)".
    iApply (wp_cast_loc _ _ _ _ (val_to_of_loc data)). iNext.
    iApply (wps_rewrite_byte with "Hbytes"). iIntros "Hbytes".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply (wp_wand with "(Hnext Hbytes)"). iIntros (r) "Hpost".
    iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd". by iFrame.
  Qed.
End Rewrite.
