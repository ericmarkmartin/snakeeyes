From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Unary Binary Stack TwoArgs.
From SnakeEyes.CPython Require Import AppendDelCode.

Local Open Scope string_scope.

Definition append_del_body kind :=
  match kind with
  | Unicode => impl_PyUnicode_AppendAndDel
  | ByteSequence => impl_PyBytes_ConcatAndDel
  end.

Definition ad_left kind := match kind with Unicode => "pleft" | ByteSequence => "pv" end.
Definition ad_right kind := match kind with Unicode => "right" | ByteSequence => "w" end.

(* The two CPython wrappers have the same instruction sequence. Their
   parameter names, called functions and translation units differ. *)
Lemma ad_entry kind first dec (a b : loc) :
  indexed_blocks (append_del_body kind first dec) (ad_left kind) (ad_right kind) a b [] !! "#0" =
    Some (expr: (Call (Val first) [@{expr} use{PtrOp} (Val a); use{PtrOp} (Val b)]) ;
          expr: (Call (Val dec) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val b))]) ;
          Return VOID)%E.
Proof. by destruct kind. Qed.

Section Body.
  Context `{!refinedcG Σ}.

  Lemma wp_append_del_body kind api first dec p q (Φ : val -> iProp Σ) :
    fntbl_entry api (append_del_body kind first dec) -∗
    WP call_pair first p q {{ _, WP call_ptr dec q {{ _, Φ VOID }} }} -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall".
    iApply (wp_pair_frame _ (ad_left kind) (ad_right kind) with "Hfn");
      [by destruct kind|by destruct kind|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    have -> : locals = [] by destruct kind, locals; try discriminate; done.
    iApply wps_goto; first apply ad_entry. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hdec".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hdec"). iIntros (v) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iApply wps_return. by iFrame.
  Qed.
End Body.
