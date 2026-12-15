From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed ListExchange.
From SnakeEyes.Iris Require Import ReuseInput ListExchange.
From SnakeEyes.CAPI Require Import Unary Stack Indexed Ternary Array Ssize Status Reference Binding.
Local Open Scope string_scope.

Definition exchange_body (get inc set drop : loc) : function := {|
  f_args := [("receiver", void*); ("key", it_layout ssize_t); ("value", void*)];
  f_local_vars := [("previous", void*)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "previous" <-{PtrOp} Call (get) [@{expr} use{PtrOp} ("receiver"); use{IntOp ssize_t} ("key") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("previous") then Goto "#2" else Goto "#5"
    ]> $
    <[ "#1" := Return (use{PtrOp} ("previous")) ]> $
    <[ "#2" :=
      expr: (Call (inc) [@{expr} use{PtrOp} ("value") ]) ;
      if{IntOp i32, None}: Call (set) [@{expr} use{PtrOp} ("receiver");
          use{IntOp ssize_t} ("key"); use{PtrOp} ("value") ] then Goto "#3" else Goto "#4"
    ]> $
    <[ "#3" :=
      expr: (Call (drop) [@{expr} use{PtrOp} ("previous") ]) ;
      Return (NULL)
    ]> $
    <[ "#4" := Goto "#1" ]> $
    <[ "#5" := Goto "#1" ]> $∅
  )%E
|}.

Section Client.
  Context `{!refinedcG Σ}.

  Definition exchange_steps inc set p i q (Φ : val -> iProp Σ) v : iProp Σ :=
    (∃ h, ⌜val_to_loc v = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ Φ v) ∨
       (⌜h.2 ≠ 0⌝ ∗ WP call_ptr inc q {{ _, WP call_three set p i q {{ status,
          ⌜val_to_Z status i32 = Some 0%Z⌝ ∗ Φ v }} }})))%I.

  Lemma wps_previous d v h blocks (Ψ : val -> iProp Σ) :
    val_to_loc v = Some h -> has_layout_loc d void* ->
    d ↦ v -∗ (d ↦|void*| -∗ Ψ v) -∗
    WPs Return (use{PtrOp} (Val d)) {{ blocks, Ψ }}.
  Proof.
    iIntros (Hv Hd) "Hd Hk".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    wps_bind. iApply (wp_deref with "Hd"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hd". rewrite Hcast. iApply wps_return. iApply "Hk".
    iExists v. by iFrame.
  Qed.

  (* Both branches return the saved strong read verbatim. The setter
     status proof excludes the defensive cleanup branch in block 3. *)
  Lemma wp_exchange_steps client get inc set drop p i q n Φ :
    val_to_Z i ssize_t = Some n ->
    fntbl_entry client (exchange_body get inc set drop) -∗
    WP call_index get p i {{ exchange_steps inc set p i q Φ }} -∗
    WP call_three client p i q {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hstart". have Hlen := val_to_Z_length _ _ _ Hi.
    iApply (wp_call (val_of_loc client) [val_of_loc p; i; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; first done.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (d rest ->) "[Hd Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? more ? Hb Hmore]; subst.
      inversion Hmore as [|c ? lastarg ? Hc Hend]; subst. inversion Hend; subst.
      simpl. iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|it_layout ssize_t| ∗ c ↦|void*| ∗ d ↦|void*| ∗ Φ v)%I).
      iSplitL "Ha Hb Hc Hd Hstart"; last first.
      { iIntros (r) "(Ha & Hb & Hc & Hd & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iApply (wp_wand with "Hstart"). iIntros (v) "H".
      iDestruct "H" as (h Hv) "[Htest H]".
      have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hd"). iIntros (Hd) "Hd".
      wps_bind. iApply (wp_deref with "Hd"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st) "Hd". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hr]|[%Hnz Huse]]".
      + rewrite bool_decide_false; last by intros Hbad; apply Hbad.
        do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iApply (wps_previous _ _ _ _ _ Hv Hd with "Hd"). iIntros "Hd". by iFrame.
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
        iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply (wp_wand with "Huse"). iIntros (u) "Hset".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
        iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
        iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
        iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iApply (wp_wand with "Hset"). iIntros (status) "[%Hzero Hr]".
        iApply wps_if; first exact Hzero. simpl.
        do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
        iApply (wps_previous _ _ _ _ _ Hv Hd with "Hd"). iIntros "Hd". by iFrame.
  Qed.
End Client.

Section Contract.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable table : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_exchange client get inc set drop p i q x xs n y w :
    val_to_Z i ssize_t = Some n -> contents table ListPayload w x = Some xs ->
    fntbl_entry client (exchange_body get inc set drop) -∗
    array_read_spec table runtime receiver owned live address ListStrong get -∗
    incref_spec runtime receiver owned inc -∗ list_set_spec table runtime receiver owned set -∗
    owned_test owned wp_if_precond -∗
    receiver p x -∗ live_argument receiver q (Some y) -∗ runtime w None -∗
    WP call_three client p i q {{ v, live_argument receiver q (Some y) ∗ receiver p x ∗
      object_post runtime owned (exchange table x xs n y w) v }}.
  Proof.
    iIntros (Hi Hxs) "Hfn Hget Hinc Hset Htest Hp Hq Hw".
    iEval (rewrite array_read_spec_equiv) in "Hget".
    iEval (rewrite incref_spec_equiv) in "Hinc".
    iEval (rewrite list_set_spec_equiv) in "Hset".
    iPoseProof (run_exchange table runtime receiver owned index_value pointer_value
      wp_if_precond live address (live_argument receiver) (array_retained owned)
      (projected_binding (array_read_call get) id) (projected_binding (call_ptr inc) (λ _, tt))
      (int_binding status_code (array_write_call set)) p i q x xs n y w Hi Hxs
      with "Hget Hinc Hset Htest Hp Hq Hw") as "H".
    iApply (wp_exchange_steps client get inc set drop p i q n _ Hi with "Hfn").
    iApply (wp_wand with "H"). iIntros (v) "[[%Hnull H]|H]".
    - iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
      iDestruct "H" as "($ & $ & H)". by rewrite object_post_equiv.
    - iDestruct "H" as (h [Hv Hnz]) "[Htest H]".
      iExists h. iFrame "Htest". iSplit; first done. iRight. iSplit; first done.
      iApply (wp_wand with "H"). iIntros (u) "H".
      iApply (wp_wand with "H"). iIntros (status) "H".
      iDestruct "H" as (out Hstatus) "[-> H]".
      iSplit; first done. iDestruct "H" as "($ & $ & H)". by rewrite object_post_equiv.
  Qed.
End Contract.
