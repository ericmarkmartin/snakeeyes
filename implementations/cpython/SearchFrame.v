From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import TypeChecks SearchCode.

Local Open Scope string_scope.

Definition search_opcode op : Z :=
  match op with Count => 1 | FirstIndex => 2 | Contains => 3 end.

Definition call_iter_search (api p q : loc) op :=
  Call (Val api) [Val p; Val q; Val (i2v (search_opcode op) i32)].

Record contains_frame := ContainsFrame {
  cseq : loc;
  cobj : loc;
  cwide : loc;
  cnarrow : loc;
  ctable : loc
}.

Definition contains_blocks get iter f :=
  subst_stmt [("seq", val_of_loc (cseq f)); ("ob", val_of_loc (cobj f));
              ("result", val_of_loc (cwide f)); ("res", val_of_loc (cnarrow f));
              ("sqm", val_of_loc (ctable f))] <$> f_code (impl_PySequence_Contains get iter).

Ltac contains_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition contains_stack f : iProp Σ :=
    (cseq f ↦|void*| ∗ cobj f ↦|void*| ∗ cwide f ↦|it_layout i64| ∗
     cnarrow f ↦|it_layout i32| ∗ ctable f ↦|void*|)%I.

  Definition contains_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (contains_stack f ∗ Φ v)%I.

  Lemma wp_contains_frame get iter api p q (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PySequence_Contains get iter) -∗
    (∀ f, ⌜has_layout_loc (cseq f) void*⌝ -∗ ⌜has_layout_loc (cobj f) void*⌝ -∗
      cseq f ↦ val_of_loc p -∗ cobj f ↦ val_of_loc q -∗ cwide f ↦|it_layout i64| -∗
      cnarrow f ↦|it_layout i32| -∗ ctable f ↦|void*| -∗
      WPs Goto "#0" {{ contains_blocks get iter f, contains_post f Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody". iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? xs ? Hb Hxs]; subst. inversion Hxs; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|r [|s [|m [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hr & Hs & Hm & _)".
      set f := ContainsFrame a b r s m.
      iExists (contains_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [] Ha Hb Hr Hs Hm").
      + iIntros (v) "[(Ha & Hb & Hr & Hs & Hm) Hpost]". simpl. by iFrame.
  Qed.

  Lemma wp_last_pointer a p (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    (a ↦|void*| -∗ Φ (val_of_loc p)) -∗ WP (use{PtrOp} (Val a))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha HΦ". iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply "HΦ". by iApply (forget_pointer with "Ha").
  Qed.

  Definition iter_args (iter a b : loc) op :=
    Call (Val iter)
      [@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b); i2v (search_opcode op) i32]%E.

  Lemma wp_iter_args iter a b p q op (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗
    (a ↦|void*| -∗ b ↦|void*| -∗ WP call_iter_search iter p q op {{ Φ }}) -∗
    WP iter_args iter a b op {{ Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_last_pointer _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_last_pointer _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
  Qed.

  Definition search_body get iter op :=
    match op with
    | Count => impl_PySequence_Count iter
    | FirstIndex => impl_PySequence_Index iter
    | Contains => impl_PySequence_Contains get iter
    end.

  Lemma wp_linear_search get iter op api p q (Φ : val -> iProp Σ) :
    op <> Contains ->
    fntbl_entry api (search_body get iter op) -∗
    WP call_iter_search iter p q op {{ Φ }} -∗ WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros (Hop) "Hfn Hcall".
    iApply (wp_type_pair_named "s" "o" with "Hfn"); [by destruct op|by destruct op|by destruct op|].
    iIntros (a b Ha Hb) "Ha Hb".
    iApply (wps_goto _ _ _ (Return (iter_args iter a b op))); first by destruct op.
    iNext. wps_bind. iApply (wp_iter_args _ _ _ _ _ _ _ Ha Hb with "Ha Hb").
    iIntros "Ha Hb". iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iApply wps_return. by iFrame.
  Qed.

  Lemma wp_sequence_in_forward contains api p q (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PySequence_In contains) -∗
    WP call_pair contains p q {{ Φ }} -∗ WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_type_pair_named "w" "v" with "Hfn"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". contains_jump.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_last_pointer _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_last_pointer _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return. by iFrame.
  Qed.
End Frame.
