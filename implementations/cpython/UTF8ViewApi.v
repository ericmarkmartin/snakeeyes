From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import StringBuffers.
From SnakeEyes.CAPI Require Import Unary Binary Stack StringBuffers.
From SnakeEyes.CPython Require Import UTF8ViewCode UTF8ViewRead UTF8ViewFrame UTF8ViewExport
  UTF8ViewSlot UTF8ViewWarm UTF8ViewSource.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Let tm := strings (codecs model).

  Definition view_api_entries api e :=
    (fntbl_entry api (view_body e) ∗ view_checks e ∗ view_router e)%I.

  Definition view_post p q old x w (v : val) :=
    (receiver p x ∗ ∃ out after, ⌜utf8_view model x w out after⌝ ∗
     view_written q old (encoded_size out) ∗ borrowed runtime read_loan missing out after v)%I.

  Theorem wp_view_open api e p q old x w :
    view_api_entries api e -∗ view_open model runtime receiver e p x w -∗ size_out q old None -∗
    WP call_pair api p q {{ view_post p q old x w }}.
  Proof.
    iIntros "(Hfn & Hchecks & #Hrouter) [Htype Hsource] Hslot".
    iDestruct "Hrouter" as "[#Hentries #Hensure]".
    iPoseProof (wp_view_export _ _ _ _ _ (bool_decide (is_Some (payload tm w x))) (view_finish model runtime receiver p x w)
      with "Hfn Hchecks [] Htype Hslot [Hsource]") as "Hcall".
    { by destruct (bool_decide (is_Some (payload tm w x))). }
    { iIntros "Htype". iApply (wp_view_source with "[$Hentries $Hensure] (Hsource Htype)"). }
    iApply (wp_wand with "Hcall"). iIntros (r) "(%k & %n & -> & Hwritten & $ & Hfinish)".
    iDestruct "Hfinish" as (out after [Hstep <-]) "Hborrow".
    iExists out, after. by iFrame.
  Qed.

  Theorem wp_PyUnicode_AsUTF8AndSize api e :
    view_api_entries api e -∗ view_protocol model runtime receiver e -∗
    utf8_api model runtime receiver api.
  Proof.
    iIntros "#Hentries #Hopen !>". iIntros (p q old x w) "Hp Hslot Hw".
    by iApply (wp_view_open with "Hentries (Hopen Hp Hw) Hslot").
  Qed.

  (* The additional full-API wrapper requests no size slot. *)
  Theorem wp_PyUnicode_AsUTF8 api e entry p x w :
    fntbl_entry entry (impl_PyUnicode_AsUTF8 api) -∗ view_api_entries api e -∗
    view_open model runtime receiver e p x w -∗
    WP call_ptr entry p {{ r, receiver p x ∗ ∃ out after, ⌜utf8_view model x w out after⌝ ∗
      borrowed runtime read_loan missing out after r }}.
  Proof.
    iIntros "Hfn Hentries Hopen".
    iApply (wp_unary _ _ "unicode" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply @wp_value.
    iPoseProof (wp_view_open _ _ _ NULL_loc None with "Hentries Hopen [//]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hp Hborrow]".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iFrame "Ha Hp". iDestruct "Hborrow" as (out after Hview) "[_ Hloan]".
    iExists out, after. by iFrame.
  Qed.
End API.
