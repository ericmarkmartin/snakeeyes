From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward Branch StringBuffers.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver exclusive : loc -> O -> iProp Σ.

  Lemma wp_bytes client api :
    fntbl_entry client (impl_client_bytes api) -∗
    bytes_api model runtime receiver api -∗ bytes_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_array client api :
    fntbl_entry client (impl_client_array api) -∗
    array_api model runtime receiver api -∗ array_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w data err Hdata) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_mutable_array client api :
    fntbl_entry client (impl_client_array api) -∗
    mutable_api model runtime exclusive api -∗ mutable_api model runtime exclusive client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w data err Hdata) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_utf8 client api :
    fntbl_entry client (impl_client_utf8 api) -∗
    utf8_api model runtime receiver api -∗ utf8_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q saved x w) "Hp Hq Hw".
    iApply (wp_forward [("receiver", PtrOp); ("length", PtrOp)]
      client api [val_of_loc p; val_of_loc q] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_bytes_size client api :
    fntbl_entry client (impl_client_bytes_size api) -∗
    bytes_size_api model runtime receiver api -∗ bytes_size_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p q old saved x w) "Hh Hp Hq Hw".
    iApply (wp_forward [("receiver", PtrOp); ("data", PtrOp); ("length", PtrOp)]
      client api [val_of_loc h; val_of_loc p; val_of_loc q] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hh Hp Hq Hw").
  Qed.

  Definition size_post h x w v :=
    (receiver h x ∗ ∃ out after, ⌜utf8_view model x w out after⌝ ∗
      ⌜val_to_Z v ssize_t = Some (encoded_size out)⌝ ∗ runtime after (pending_error out))%I.

  (* The size slot is initialized on both paths, including the -1
     stored by PyUnicode_AsUTF8AndSize on an encoding error. *)
  Lemma wp_utf8_size client api h x w :
    fntbl_entry client (impl_client_utf8_size api) -∗
    utf8_api model runtime receiver api -∗ receiver h x -∗ runtime w None -∗
    WP call_ptr client h {{ size_post h x w }}.
  Proof.
    iIntros "Hfn #Hapi Hh Hw".
    iApply (wp_call (val_of_loc client) [val_of_loc h] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (q rest ->) "[Hq Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|p ? t1 ? Hp H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Hp _]".
      iExists (λ v, (p ↦|void*| ∗ q ↦|it_layout ssize_t| ∗ size_post h x w v)%I).
      iSplitL "Hp Hq Hh Hw"; last first.
      { iIntros (v) "(Hp & Hq & Hv)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /AddrOf /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Hp"); [by right|apply val_to_of_loc|exact Hp|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Hp". rewrite mem_cast_id_loc.
      iApply @wp_value. iDestruct "Hq" as (old Hold Hq) "Hq".
      iPoseProof ("Hapi" $! h q (Some old) x w with "Hh [Hq] Hw") as "Hcall"; first by iFrame.
      iApply (wp_wand with "Hcall"). iIntros (ptr) "[Hh H]".
      iDestruct "H" as (out after H) "[Hq Hloan]".
      iDestruct (restore_borrow with "Hloan") as "Hw".
      iDestruct "Hq" as (v [_ Hv]) "Hq". unfold Ssize.index_value in Hv.
      have Hsize := val_to_Z_length _ _ _ Hv.
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      wps_bind. iApply (wp_deref with "Hq"); [by right|apply val_to_of_loc|exact Hq|exact Hsize|].
      iNext. iIntros (st2) "Hq". rewrite (mem_cast_id_int _ _ _ Hv). iApply wps_return.
      iSplitL "Hp". { iExists (val_of_loc h). iFrame. eauto using val_of_loc_n_length. }
      iSplitL "Hq". { iExists v. by iFrame. }
      iFrame "Hh". iExists out, after. by iFrame.
  Qed.

  (* These single-call lemmas also accept a concrete runtime row.
     The continuation becomes usable after the byte access. *)
  Lemma wp_first_loan client api p data (R : iProp Σ) :
    fntbl_entry client (impl_client_first api) -∗
    WP call_ptr api p {{ v, ∃ k P, read_loan k data v P ∗ (P -∗ R) }} -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v u8 = Some (hd 0 data)⌝ ∗ R }}.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_unary with "Hfn"). iIntros (arg blocks Harg) "Harg".
    rewrite /subst_stmt /subst_l /subst /LValue /=.
    wps_bind. wp_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg"); [by right|apply val_to_of_loc|exact Harg|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (v) "(%k & %P & Hread & Hnext)".
    iDestruct (read_first with "Hread") as (b frac [Hv Hfirst]) "[Hb Hclose]".
    iApply (wp_cast_loc _ _ k); first done. iNext.
    iApply (wp_deref with "Hb"); [by right|exact Hv|by apply has_layout_loc_1|done|].
    iNext. iIntros (st2) "Hb".
    have Hbyte : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    rewrite (mem_cast_id_int _ _ _ Hbyte). iApply wps_return.
    iSplitL "Harg". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    iSplit; first by rewrite -Hfirst. by iApply ("Hnext" with "(Hclose Hb)").
  Qed.

  Lemma wp_first client api p x data w err :
    buffer (codecs model) ByteArray w x = Some data ->
    fntbl_entry client (impl_client_first api) -∗ array_api model runtime receiver api -∗
    receiver p x -∗ runtime w err -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v u8 = Some (hd 0 data)⌝ ∗ receiver p x ∗ runtime w err }}.
  Proof.
    iIntros (Hdata) "Hfn #Hapi Hp Hw".
    iApply (wp_first_loan with "Hfn").
    iPoseProof ("Hapi" $! p x w data err with "[//] Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & %k & _ & Hread)".
    iExists k, (runtime w err). iFrame "Hread". iIntros "Hw". by iFrame.
  Qed.

  Lemma wp_zero_first_loan client api p c data (R : iProp Σ) :
    fntbl_entry client (impl_client_zero_first api) -∗
    WP call_ptr api p {{ v, ∃ k K, mutable_loan k (c :: data) v K ∗ (K (0 :: data) -∗ R) }} -∗
    WP call_ptr client p {{ _, R }}.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_unary with "Hfn"). iIntros (arg blocks Harg) "Harg".
    rewrite /subst_stmt /subst_l /subst /LValue /=.
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 u8) 0); [done|done|]. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Harg"); [by right|apply val_to_of_loc|exact Harg|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Harg". rewrite mem_cast_id_loc.
    iApply (wp_wand with "Hcall"). iIntros (v) "(%k & %K & Hwrite & Hnext)".
    iDestruct (write_first with "Hwrite") as "(%Hv & Hb & Hclose)".
    iApply wps_assign; [by right|exact Hv|]. iModIntro. iFrame "Hb". iSplit; first done.
    iNext. iIntros "Hz". iMod ("Hclose" with "Hz") as "HK".
    iModIntro. iApply wps_return.
    iSplitL "Harg". { iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length. }
    by iApply "Hnext".
  Qed.

  Lemma wp_zero_first client api p x c data w err :
    buffer (codecs model) ByteArray w x = Some (c :: data) ->
    fntbl_entry client (impl_client_zero_first api) -∗ mutable_api model runtime exclusive api -∗
    exclusive p x -∗ runtime w err -∗
    WP call_ptr client p {{ _, exclusive p x ∗ ∃ after, runtime after err ∗
      ⌜buffer (codecs model) ByteArray after x = Some (0 :: data)⌝ }}.
  Proof.
    iIntros (Hdata) "Hfn #Hapi Hp Hw".
    iApply (wp_zero_first_loan _ _ _ c data with "Hfn").
    iPoseProof ("Hapi" $! p x w (c :: data) err with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "(%k & _ & Hwrite)".
    iExists k, _. iFrame "Hwrite". iIntros "(%after & %Hafter & Hp & Hw)".
    iFrame "Hp". iExists after. iFrame. iPureIntro. exact (proj1 (proj2 (proj2 Hafter))).
  Qed.
End Clients.

From SnakeEyes.CAPI Require Import Indexed CString Ssize Reference ObjectCall Codecs.
From SnakeEyes.Examples.StringBuffers Require Import Copy.

Local Open Scope Z_scope.

Section CopyFirst.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition copy_access :=
    (□ ∀ p x, owned p x -∗ wp_if_precond p ∗ receiver p x ∗ (receiver p x -∗ owned p x))%I.

  Local Notation copied := (input_call (codecs model) (CopyBytes Bytes)).

  Definition copy_error src data w :=
    (byte_buffer src data ∗ ∃ err after,
      ⌜copied data w (Raised err) after⌝ ∗ runtime after (Some err))%I.

  Definition copy_done src data w :=
    (byte_buffer src data ∗ ∃ x mid after, ⌜copied data w (Returned x) mid ∧
      release x None mid after⌝ ∗ runtime after None)%I.

  Lemma wp_copied_view view dec p x src data w mid :
    p.2 ≠ 0 -> copied data w (Returned x) mid ->
    bytes_size_api model runtime receiver view -∗ decref_spec runtime owned release dec -∗
    byte_buffer src data -∗ receiver p x -∗ (receiver p x -∗ owned p x) -∗ runtime mid None -∗
    copy_view view dec p data (copy_done src data w).
  Proof.
    iIntros (Hnz Hstep) "#Hview #Hdrop Hsrc Hp Hclose Hw".
    iIntros (s n old saved) "Hs Hn".
    iPoseProof ("Hview" $! p s n (Some old) (Some saved) x mid with "Hp Hs Hn Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%out & %Hv & Hp & %written & %amount & %after & %Hsize & Hn & Hs)".
    destruct (counted_bytes _ _ _ _ _ _ _ _ (proj2 Hstep) Hsize) as (k & -> & -> & -> & ->).
    iFrame "Hn". iSplit; first done. iDestruct "Hs" as (ptr) "[Hs Hloan]".
    iExists k, ptr. iFrame "Hs".
    iApply (read_loan_wand with "Hloan"). iIntros "Hw".
    iPoseProof ("Hdrop" $! (val_of_loc p) (Some x) mid None with "[Hp Hclose] Hw") as "Hcall".
    { iExists p. iSplit; first by iPureIntro; split; [apply val_to_of_loc|done]. by iApply "Hclose". }
    iApply (wp_wand with "Hcall"). iIntros (r) "(%last & %Hrelease & Hw)".
    iFrame "Hsrc". iExists x, mid, last. by iFrame.
  Qed.

  (* After a successful construction this counted view cannot fail.
     A zero-length copy reads its terminator. *)
  Theorem wp_client_copy_first client view new dec src iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry client (impl_client_copy_first view new dec) -∗
    sized_input_spec (codecs model) runtime owned (CopyBytes Bytes) new -∗
    bytes_size_api model runtime receiver view -∗ decref_spec runtime owned release dec -∗
    copy_access -∗ byte_buffer src data -∗ runtime w None -∗
    WP call_index client src iv {{ copy_result data (copy_error src data w) (copy_done src data w) }}.
  Proof.
    iIntros (Hi) "Hfn #Hnew #Hview #Hdrop #Haccess Hsrc Hw".
    iApply (wp_copy_first _ _ _ _ _ _ _ _ _ _ Hi with "Hfn").
    iPoseProof ("Hnew" $! src iv data w with "[//] Hsrc Hw") as "Hcall".
    iEval (rewrite -object_resources_equiv /=) in "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hsrc Hresult]".
    iDestruct "Hresult" as (out mid Hstep) "Hresult".
    destruct out as [x|err]; iDestruct "Hresult" as "[Href Hw]".
    - iDestruct "Href" as (p [Hv Hnz]) "Hp".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iDestruct ("Haccess" with "Hp") as "(Htest & Hp & Hclose)".
      iRight. iExists p. iFrame "Htest". iSplit; first by iPureIntro; split; last intros ->.
      by iApply (wp_copied_view _ _ _ _ _ _ _ _ Hnz Hstep with "Hview Hdrop Hsrc Hp Hclose Hw").
    - iLeft. iFrame "Href Hsrc". iExists err, mid. by iFrame.
  Qed.
End CopyFirst.

From SnakeEyes.Examples.StringBuffers Require Import ArrayFrame ArrayFirst ArrayZero.

Section ArrayClients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Local Notation copied := (input_call (codecs model) (CopyBytes ByteArray)).

  Definition array_error src data w :=
    (byte_buffer src data ∗ ∃ err after,
      ⌜copied data w (Raised err) after⌝ ∗ runtime after (Some err))%I.

  Lemma wp_copy_array (access : loc -> O -> iProp Σ) new src iv data w (K : loc -> iProp Σ) :
    val_to_Z iv ssize_t = Some (character_count data) ->
    sized_input_spec (codecs model) runtime owned (CopyBytes ByteArray) new -∗
    copy_access access owned -∗ byte_buffer src data -∗ runtime w None -∗
    (∀ p x mid, ⌜p.2 ≠ 0 ∧ copied data w (Returned x) mid⌝ -∗
      byte_buffer src data -∗ access p x -∗ (access p x -∗ owned p x) -∗ runtime mid None -∗ K p) -∗
    WP call_index new src iv {{ array_created (array_error src data w) K }}.
  Proof.
    iIntros (Hi) "#Hnew #Haccess Hsrc Hw Hnext".
    iPoseProof ("Hnew" $! src iv data w with "[//] Hsrc Hw") as "Hcall".
    iEval (rewrite -object_resources_equiv /=) in "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hsrc Hresult]".
    iDestruct "Hresult" as (out mid Hstep) "Hresult".
    destruct out as [x|err]; iDestruct "Hresult" as "[Href Hw]".
    - iDestruct "Href" as (p [Hv Hnz]) "Hp".
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iDestruct ("Haccess" with "Hp") as "(Htest & Hp & Hclose)".
      iRight. iExists p. iFrame "Htest". iSplit; first by iPureIntro; split; last intros ->.
      by iApply ("Hnext" with "[] Hsrc Hp Hclose Hw").
    - iLeft. iFrame "Href Hsrc". iExists err, mid. by iFrame.
  Qed.

  Definition array_read_done src data w :=
    (byte_buffer src data ∗ ∃ x mid after, ⌜copied data w (Returned x) mid ∧
      release x None mid after⌝ ∗ runtime after None)%I.

  Theorem wp_client_array_first receiver client new dec first view src iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry client (impl_client_array_first new dec first) -∗
    fntbl_entry first (impl_client_first view) -∗
    sized_input_spec (codecs model) runtime owned (CopyBytes ByteArray) new -∗
    array_api model runtime receiver view -∗ decref_spec runtime owned release dec -∗
    copy_access receiver owned -∗ byte_buffer src data -∗ runtime w None -∗
    WP call_index client src iv
      {{ copy_result data (array_error src data w) (array_read_done src data w) }}.
  Proof.
    iIntros (Hi) "Hfn Hfirst Hnew Hview #Hdrop Haccess Hsrc Hw".
    iApply (wp_array_first _ _ _ _ _ _ _ _ _ _ Hi with "Hfn").
    iApply (wp_copy_array _ _ _ _ _ _ _ Hi with "Hnew Haccess Hsrc Hw").
    iIntros (p x mid [Hnz Hstep]) "Hsrc Hp Hclose Hw".
    iPoseProof (wp_first _ _ _ _ _ _ _ _ _ _ (proj2 Hstep)
      with "Hfirst Hview Hp Hw") as "Hread".
    iApply (wp_wand with "Hread"). iIntros (v) "($ & Hp & Hw)".
    iPoseProof ("Hdrop" $! (val_of_loc p) (Some x) mid None with "[Hp Hclose] Hw") as "Hcall".
    { iExists p. iSplit; first by iPureIntro; split; [apply val_to_of_loc|done]. by iApply "Hclose". }
    iApply (wp_wand with "Hcall"). iIntros (r) "(%last & %Hrelease & Hw)".
    iFrame "Hsrc". iExists x, mid, last. by iFrame.
  Qed.

  Definition cleared_head (data : text) :=
    match data with [] => [] | _ :: rest => 0 :: rest end.

  Definition array_zero_done src data w p :=
    (byte_buffer src data ∗ ∃ x mid after, ⌜copied data w (Returned x) mid ∧
      buffer (codecs model) ByteArray after x = Some (cleared_head data) ∧
      (match data with [] => after = mid | _ :: _ => ∃ k,
        array_view model mid x k data ∧ updated model x k data mid (cleared_head data) after end)⌝ ∗ owned p x ∗ runtime after None)%I.

  Theorem wp_client_array_zero exclusive client new zero view src iv data w :
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry client (impl_client_array_zero new zero) -∗
    fntbl_entry zero (impl_client_zero_first view) -∗
    sized_input_spec (codecs model) runtime owned (CopyBytes ByteArray) new -∗
    mutable_api model runtime exclusive view -∗
    copy_access exclusive owned -∗ byte_buffer src data -∗ runtime w None -∗
    WP call_index client src iv
      {{ array_zero_post (array_error src data w) (array_zero_done src data w) }}.
  Proof.
    iIntros (Hi) "Hfn Hzero Hnew #Hview Haccess Hsrc Hw".
    iApply (wp_array_zero _ _ _ _ _ _ _ _ Hi with "Hfn").
    iApply (wp_copy_array _ _ _ _ _ _ _ Hi with "Hnew Haccess Hsrc Hw").
    iIntros (p x mid [Hnz Hstep]) "Hsrc Hp Hclose Hw".
    rewrite /array_zero_work. destruct data as [|b rest].
    - rewrite bool_decide_false; last by intros H; apply H.
      iFrame "Hsrc". iExists x, mid, mid. iFrame "Hw". iSplit; last by iApply "Hclose".
      iPureIntro. exact (conj Hstep (conj (proj2 Hstep) eq_refl)).
    - rewrite bool_decide_true; last by rewrite /character_count /=; lia.
      iApply (wp_zero_first_loan _ _ _ b rest with "Hzero").
      iPoseProof ("Hview" $! p x mid (b :: rest) None with "[] Hp Hw") as "Hcall".
      { iPureIntro. split; [exact (proj2 Hstep)|discriminate]. }
      iApply (wp_wand with "Hcall"). iIntros (v) "(%k & %Hview & Hwrite)".
      iExists k, _. iFrame "Hwrite". iIntros "(%after & %Hupdated & Hp & Hw)".
      iFrame "Hsrc". iExists x, mid, after. iFrame "Hw". iSplit; last by iApply "Hclose".
      iPureIntro. split; first done. split; first exact (proj1 (proj2 (proj2 Hupdated))).
      by exists k.
  Qed.
End ArrayClients.
