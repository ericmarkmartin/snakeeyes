From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Fields ReserveFields ReserveCells ArgumentPayloadCode.

Local Open Scope string_scope.
Local Notation layout := struct_ArgumentPayload.

Lemma argument_payload_layout :
  ly_size layout = 40%nat ∧
  offset_of (sl_members layout) "owner" = Some 16%nat ∧
  offset_of (sl_members layout) "target" = Some 24%nat ∧
  offset_of (sl_members layout) "spare" = Some 32%nat.
Proof. done. Qed.

Definition payload_field (a : loc) name :=
  (use{PtrOp} ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{layout} name))%E.

Section Read.
  Context `{!refinedcG Σ}.

  (* Keep the full shares through all reads so the destructor can
     eventually return every byte to the allocator. *)
  Definition payload_words p owner target spare :=
    (loc_in_bounds p (ly_size layout) ∗ pointer_word (p at{layout}ₗ "owner") owner ∗
      pointer_word (p at{layout}ₗ "target") target ∗
      pointer_word (p at{layout}ₗ "spare") spare)%I.

  Lemma read_payload_field a p name v :
    has_layout_loc a void* -> is_Some (index_of (sl_members layout) name) ->
    loc_in_bounds p (ly_size layout) -∗
    reads_ptr (a ↦ val_of_loc p ∗ pointer_word (p at{layout}ₗ name) v)
      (payload_field a name) v.
  Proof.
    iIntros (Ha Hname) "#Hb".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply read_word. by iApply (read_embedded _ _ _ layout name Hname with "Hb Hcast").
  Qed.

  Lemma wp_payload_finalize api callback p owner target spare (Q : iProp Σ) :
    fntbl_entry api (impl_argument_payload_finalize callback) -∗
    payload_words p owner target spare -∗
    WP call_pair callback owner spare {{ _, Q }} -∗
    WP call_ptr api p {{ _, payload_words p owner target spare ∗ Q }}.
  Proof.
    iIntros "Hfn (#Hb & Ho & Ht & Hs) Hcall".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (read_payload_field a p "owner" owner Ha ltac:(by eexists)
      with "Hb") as "#Howner".
    iPoseProof (read_payload_field a p "spare" spare Ha ltac:(by eexists)
      with "Hb") as "#Hspare".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Howner" with "[$Ha $Ho]"). iIntros "[Ha Ho]".
    iApply ("Hspare" with "[$Ha $Hs]"). iIntros "[Ha Hs]".
    iApply (wp_wand with "Hcall"). iIntros (ignored) "HQ".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iFrame.
  Qed.
End Read.
