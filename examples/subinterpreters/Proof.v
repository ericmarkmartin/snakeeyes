From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle Subinterpreters.
From SnakeEyes.Iris Require Import Contract ThreadAPI Subinterpreters.
From SnakeEyes.CAPI Require Import Binding Unary Nullary Forward Stack ThreadAPI Subinterpreters.
From SnakeEyes.Examples.Subinterpreters Require Import Code.

Section Clients.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable sub : subinterpreter_model W T I.
  Variable runtime : W -> iProp Σ.
  Variable saved : T -> I -> iProp Σ.
  Variable child_claim : I -> iProp Σ.
  Variable retired : T -> I -> iProp Σ.
  Variable handles : state_handles T I.
  Local Notation address := (thread_address handles).
  Local Notation start := (new_api model worker ops sub runtime saved child_claim handles).
  Local Notation stop := (end_api model worker ops sub runtime child_claim retired handles).

  Lemma wp_new client api :
    fntbl_entry client (impl_client_new api) -∗ start api -∗ start client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hcan) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_end client api :
    fntbl_entry client (impl_client_end api) -∗ stop api -∗ stop client.
  Proof.
    iIntros "#Hfn #Hapi !>" (u j w Hcan) "Hchild Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc (address u)] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" $! u j w with "[//] Hchild Hw").
  Qed.

  Theorem wp_roundtrip client restore get finish create t i w :
    can_visit model worker ops sub t i w ->
    fntbl_entry client (impl_client_roundtrip restore get finish create) -∗
    thread_api model worker runtime handles get -∗ start create -∗ stop finish -∗
    attach_api model worker runtime saved handles restore -∗ runtime w -∗
    WP Call (Val client) [] {{ v, ⌜thread_result handles (Some t) v⌝ ∗
      visit_post model worker ops sub runtime retired t i w }}.
  Proof.
    iIntros (Hcan) "Hfn Hget Hnew Hend Hrestore Hw".
    iPoseProof (wp_visit_calls model worker ops sub runtime saved child_claim retired handles
      get create finish restore t i w Hcan with "Hget Hnew Hend Hrestore Hw") as "Hcall".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (c rest ->) "[Hc Hrest]".
    iDestruct (big_sepL2_cons_inv_r with "Hrest") as (p tail ->) "[Hp Htail]".
    iDestruct (big_sepL2_nil_inv_r with "Htail") as %->. simpl.
    iExists (λ v, (c ↦|void*| ∗ p ↦|void*| ∗ ⌜thread_result handles (Some t) v⌝ ∗
      visit_post model worker ops sub runtime retired t i w)%I).
    iSplitL "Hc Hp Hcall"; last (iIntros (v) "(Hc & Hp & H)"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcall"). iIntros (parent) "[%Hparent Hnew]".
    have -> := thread_result_eq handles t parent Hparent.
    iApply (wps_store _ _ _ PtrOp _ _ (val_of_loc_n_length _ _) with "Hp").
    iIntros (Hp) "Hp". wps_bind.
    iApply (wp_wand with "Hnew"). iIntros (child) "H".
    iDestruct "H" as (u Hchild) "Hend". have -> := thread_result_eq handles u child Hchild.
    iApply (wps_store _ _ _ PtrOp _ _ (val_of_loc_n_length _ _) with "Hc").
    iIntros (Hc) "Hc". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "Hend"). iIntros (?) "Hrestore".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hp with "Hp"). iIntros "Hp".
    iApply (wp_wand with "Hrestore"). iIntros (?) "Hget".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "Hget"). iIntros (result) "H". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp". by iFrame.
  Qed.
End Clients.
