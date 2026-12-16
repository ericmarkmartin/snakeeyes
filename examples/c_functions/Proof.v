From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Runtime Require Import Result Effects MethodDef CFunctions.
From SnakeEyes.Iris Require Import CFunctions.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Stack Reference Forward CFunctions.
From SnakeEyes.Examples.CFunctions Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : function_model W O Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.
  Local Notation make := (create_api m runtime receiver owned N address code).
  Local Notation ref := (reference receiver).
  Local Notation self_spec := (self_api m runtime receiver live pointer_of).
  Local Notation code_spec := (code_api m runtime receiver address).
  Local Notation flag_spec := (flags_api m runtime receiver).

  Lemma wp_new client api :
    fntbl_entry client (impl_client_new api) -∗ make Basic api -∗ make Basic client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! dp p q r d self module cls w with "[//] Hd Hp Hq Hr Hw").
  Qed.

  Lemma wp_extended client api :
    fntbl_entry client (impl_client_extended api) -∗
    make WithModule api -∗ make WithModule client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn"); [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" $! dp p q r d self module cls w with "[//] Hd Hp Hq Hr Hw").
  Qed.

  Lemma wp_method client api :
    fntbl_entry client (impl_client_method api) -∗ make WithClass api -∗ make WithClass client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    iPoseProof ("Hapi" $! dp p q r d self module cls w with "[//] Hd Hp Hq Hr Hw") as "Hcall".
    iApply (wp_forward [("def",PtrOp); ("self",PtrOp); ("module",PtrOp); ("cls",PtrOp)]
      client api [val_of_loc dp; val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  (* The two macros pass null for the omitted arguments. Their client
     contracts are the same as those obtained via the exported functions. *)
  Lemma wp_macro client api :
    fntbl_entry client (impl_client_macro api) -∗ make WithClass api -∗ make Basic client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    destruct Hok as [[-> ->] _]. iDestruct "Hq" as %->. iDestruct "Hr" as %->.
    iPoseProof ("Hapi" $! dp p NULL_loc NULL_loc d self None None w
      with "[] Hd Hp [] [] Hw") as "Hcall"; [done|done|done|].
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    do 2 iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Hv". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Lemma wp_macro_ex client api :
    fntbl_entry client (impl_client_macro_ex api) -∗ make WithClass api -∗ make WithModule client.
  Proof.
    iIntros "#Hfn #Hapi !>" (dp p q r d self module cls w Hok) "#Hd Hp Hq Hr Hw".
    destruct Hok as [-> _]. iDestruct "Hr" as %->.
    iPoseProof ("Hapi" $! dp p q NULL_loc d self module None w
      with "[] Hd Hp Hq [] Hw") as "Hcall"; [done|done|].
    iApply (wp_three _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc". iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return.
    iFrame "Hv". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply (forget_pointer with "Hc").
  Qed.

  Lemma wp_flags client api :
    fntbl_entry client (impl_client_flags api) -∗ flag_spec api -∗ flag_spec client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f w) "Hf Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hf Hw").
  Qed.

  Lemma wp_code client api :
    fntbl_entry client (impl_client_code api) -∗ code_spec api -∗ code_spec client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f w) "Hf Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hf Hw").
  Qed.

  Lemma wp_self client api :
    fntbl_entry client (impl_client_self api) -∗ self_spec api -∗ self_spec client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h f w) "Hf Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hf Hw").
  Qed.
  (* A real generated two-argument callback. The first argument may
     also be a null pointer with no provenance information. *)
  Lemma wp_echo client retain :
    fntbl_entry client (impl_client_echo retain) -∗
    incref_spec runtime receiver owned retain -∗
    callback_api runtime receiver owned live pointer_of (λ _ x, succeed x) client.
  Proof.
    iIntros "#Hfn #Hinc !>" (s p self x w Hself) "Hx Hw".
    have Hwidth : has_layout_val s void*.
    { apply val_to_loc_length. destruct self as [y|].
      - destruct Hself as [_ [Hval _]]. by eexists.
      - by eexists. }
    iApply (wp_call (val_of_loc client) [s;val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first done. constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ optional_ref owned (Some x) v ∗
        ref p x ∗ runtime w None)%I). iSplitL.
      + iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
        iPoseProof ("Hinc" $! p (Some x) w None with "Hx Hw") as "Hcall".
        iApply (wp_wand with "Hcall"). iIntros (v) "(Hx & Howned & Hw)".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
        iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply wps_return.
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iSplitL "Ha"; first by iExists s; iFrame.
        by iFrame.
      + iIntros (v) "(Ha & Hb & Howned & Hx & Hw)". iFrame "Ha Hb". iSplitR; first done.
        iExists (Returned x). iFrame "Howned". iExists w. by iFrame.
  Qed.
  (* Calling a retrieved function pointer requires a separate proof for
     that code and convention. Neither getter certifies the prototype. *)
  Lemma wp_direct_known client get_code get_self h p x w (b : builtin O Fn) invoke (R : iProp Σ) :
    convention_of (flags b) = Some OneArg ->
    fntbl_entry client (impl_client_direct get_code get_self) -∗
    WP call_ptr get_code h {{ v, ⌜v = val_of_loc (address (callback_code b))⌝ ∗
       WP call_ptr get_self h {{ z, ⌜borrowed live pointer_of w (exposed_self b) z⌝ ∗
         R ∗ runtime w None }} }} -∗
    callback_api runtime receiver owned live pointer_of invoke (address (callback_code b)) -∗
    ref p x -∗
    WP call_pair client h p {{ v, R ∗ ref p x ∗
       object_post runtime owned (invoke (exposed_self b) x w) v }}.
  Proof.
    iIntros (Hkind) "Hfn Hget Hcallback Hx".
    iApply (wp_call (val_of_loc client) [val_of_loc h; val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (s rest ->) "[Hs Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (k tail ->) "[Hk Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|t ? tail ? Ht Htail]; subst. inversion Htail; subst.
      simpl. iDestruct "Hargs" as "(Ha & Ht & _)".
      iExists (λ v, (a ↦|void*| ∗ t ↦|void*| ∗ s ↦|void*| ∗ k ↦|void*| ∗
        R ∗ ref p x ∗ object_post runtime owned (invoke (exposed_self b) x w) v)%I).
      iSplitL; last first.
      { iIntros (v) "(Ha & Ht & Hs & Hk & Hpost)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hget"). iIntros (v) "[-> Hself]".
      iApply (wps_store _ _ _ PtrOp with "Hk"); first apply val_of_loc_n_length.
      iIntros (Hk) "Hk". wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hself"). iIntros (z) "(%Hborrow & HR & Hw)".
      have Hpointer : is_Some (val_to_loc z).
      { destruct (exposed_self b) as [self|] eqn:Hobj; simpl in Hborrow.
        - destruct Hborrow as [_ [Hz _]]. by eexists.
        - by eexists. }
      have Hwidth := val_to_loc_length _ Hpointer.
      destruct Hpointer as [self Hptr].
      have Hcast : mem_cast_id z PtrOp by intros st; rewrite /mem_cast /= Hptr.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hs"). iIntros (Hs) "Hs". wps_bind.
      iApply wp_call_bind. iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk". simpl.
      iApply (wp_deref with "Hs"); [by right|apply val_to_of_loc|exact Hs|exact Hwidth|].
      iNext. iIntros (st) "Hs". rewrite Hcast.
      iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
      iPoseProof (wp_invoke _ _ _ _ _ _ _ _ _ _ _ _ Hborrow with "Hcallback Hx Hw") as "H".
      iApply (wp_wand with "H"). iIntros (r) "[Hx Hr]".
      iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
      iDestruct (forget_pointer _ _ Ht with "Ht") as "Ht".
      iDestruct (forget_pointer _ _ Hk with "Hk") as "Hk".
      iApply wps_return. by iFrame.
  Qed.

  Theorem wp_direct client get_code get_self h p f x w b invoke :
    inspect m w f = Some b ->
    convention_of (flags b) = Some OneArg ->
    fntbl_entry client (impl_client_direct get_code get_self) -∗
    code_spec get_code -∗ self_spec get_self -∗
    callback_api runtime receiver owned live pointer_of invoke (address (callback_code b)) -∗
    ref h f -∗ ref p x -∗ runtime w None -∗
    WP call_pair client h p {{ v, ref h f ∗ ref p x ∗
       object_post runtime owned (invoke (exposed_self b) x w) v }}.
  Proof.
    iIntros (Hview Hkind) "Hfn Hget Hself Hcallback Hf Hx Hw".
    iApply (wp_direct_known client get_code get_self h p x w b invoke (ref h f)
      Hkind with "Hfn [Hget Hself Hf Hw] Hcallback Hx").
    iPoseProof (wp_known_code _ _ _ _ _ _ _ _ _ Hview with "Hget Hf Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & Hf & Hw)".
    by iApply (wp_known_self _ _ _ _ _ _ _ _ _ _ Hview with "Hself Hf Hw").
  Qed.

  Corollary wp_direct_echo client get_code get_self retain h p f x w b :
    inspect m w f = Some b -> convention_of (flags b) = Some OneArg ->
    fntbl_entry client (impl_client_direct get_code get_self) -∗
    fntbl_entry (address (callback_code b)) (impl_client_echo retain) -∗
    incref_spec runtime receiver owned retain -∗
    code_spec get_code -∗ self_spec get_self -∗
    ref h f -∗ ref p x -∗ runtime w None -∗
    WP call_pair client h p {{ v, ref h f ∗ ref p x ∗ optional_ref owned (Some x) v ∗ runtime w None }}.
  Proof.
    iIntros (Hview Hkind) "Hfn Hecho Hinc Hcode Hself Hf Hx Hw".
    iPoseProof (wp_echo with "Hecho Hinc") as "Hcb".
    iPoseProof (wp_direct _ _ _ _ _ _ _ _ _ (λ _ x, succeed x) Hview Hkind
       with "Hfn Hcode Hself Hcb Hf Hx Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "($ & $ & H)".
    by iDestruct "H" as (out after [-> ->]) "[$ $]".
  Qed.
End Clients.

From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Calls.

Section Relay.
  Context `{!refinedcG Σ} {W Id E : Type}.
  Variable public : call_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Local Notation ref := (reference owned).
  Local Notation recursive := (noargs_spec public runtime ref owned).

  (* The first concrete step enters the C function. A recursive use of
     the abstract call specification only becomes available under that
     step. The public call's result and indicator pass through unchanged. *)
  Lemma wp_relay live address fn api :
    fntbl_entry fn (impl_client_relay api) -∗
    ▷ recursive api -∗
    callback_api runtime owned owned live address
      (λ _ x, apply_call public x None None) fn.
  Proof.
    iIntros "#Hfn #Hcall !>" (s p self x w Hself) "Hx Hw".
    have Hwidth : has_layout_val s void*.
    { apply val_to_loc_length. destruct self as [y|].
      - destruct Hself as [_ [Hval _]]. by eexists.
      - by eexists. }
    iApply (wp_call (val_of_loc fn) [s;val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first done. constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ ref p x ∗
        object_post runtime owned (apply_call public x None None w) v)%I). iSplitL.
      + iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
        iApply (wp_wand with "(Hcall Hx Hw)"). iIntros (v) "H".
        iApply wps_return. iFrame "H".
        iSplitL "Ha"; first by iExists s; iFrame.
        by iApply (forget_pointer with "Hb").
      + iIntros (v) "(Ha & Hb & Hx & H)". iFrame "Ha Hb". iSplitR; first done.
        iDestruct "H" as (out after Hrun) "Hout".
        iExists out. destruct out; iDestruct "Hout" as "[$ Hw]"; iExists after; by iFrame.
  Qed.
End Relay.
