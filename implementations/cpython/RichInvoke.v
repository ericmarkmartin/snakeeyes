From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Stack Reference.
From SnakeEyes.CPython Require Import RichFrame RichModel RichTypes RichTables RichProbe.

Local Open Scope string_scope.

Definition rd_op_arg env s f :=
  if rd_reverse s then (use{IntOp i32} (rd_index (it_layout i32) (rd_swaps env) (rd_op f)))%E
  else (use{IntOp i32} (Val (rd_op f)))%E.

Definition rd_call env s f :=
  (Call (use{PtrOp} (Val (rd_func f)))
    [@{expr} use{PtrOp} (Val (rd_select s (rd_left f) (rd_right f)));
      use{PtrOp} (Val (rd_select s (rd_right f) (rd_left f))); rd_op_arg env s f])%E.

Definition rd_compare_result env s f :=
  IfS (IntOp i32) (Some (rd_release s))
    (BinOp (NeOp i32) PtrOp PtrOp (use{PtrOp} (Val (rd_res f)))%E (Val (rd_declined env)))
    (Goto (rd_return s)) (Goto (rd_decline s)).

Definition rd_call_stmt env s f :=
  (Val (rd_res f) <-{PtrOp} rd_call env s f; rd_compare_result env s f)%E.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.

  Local Notation pair := (rd_pair runtime receiver).
  Local Notation lookup := (rd_lookup slots).

  Definition rd_swap_access : iProp Σ :=
    (□ ∀ op w, runtime w None -∗
      rd_swap_cell env op ∗ (rd_swap_cell env op -∗ runtime w None))%I.

  Definition rd_callbacks : iProp Σ :=
    (□ ∀ fn p q i op x y w, ⌜lookup w x = Some fn⌝ -∗
      ⌜val_to_Z i i32 = Some (comparison_code op)⌝ -∗
      receiver p x -∗ receiver q y -∗ runtime w None -∗
      WP Call (Val (fn_loc fn)) [Val p; Val q; Val i] {{ v,
        receiver p x ∗ receiver q y ∗
        object_post runtime owned (rd_invoke slots fn op x y w) v }})%I.

  Definition rd_action s fn op x y :=
    rd_invoke slots fn (rd_opcode s op) (rd_select s x y) (rd_select s y x).

  Lemma wp_rd_invoke s f t p q i seen fn op x y w (Φ : val -> iProp Σ) :
    rd_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    lookup w (rd_select s x y) = Some fn ->
    rd_swap_access -∗ rd_callbacks -∗ rd_armed f t p q i seen fn -∗ pair p q x y w -∗
    (∀ v, rd_idle f t p q i seen -∗ receiver p x -∗ receiver q y -∗
      object_post runtime owned (rd_action s fn op x y w) v -∗ Φ v) -∗
    WP rd_call env s f {{ Φ }}.
  Proof.
    iIntros ((_ & Ha & Hb & Hc & _ & _ & Hf) Hi Hlookup) "#Hswaps #Hcallbacks
      ((Ht & Ha & Hb & Hc) & Hr & Hcheck & Hf) (Hp & Hq & Hw) Hnext".
    rewrite /rd_call. iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hf with "Hf"). iIntros "Hf".
    iPoseProof (forget_pointer _ _ Hf with "Hf") as "Hf".
    rewrite /rd_action /rd_opcode /rd_op_arg /rd_select.
    rewrite /rd_select in Hlookup. destruct (rd_reverse s).
    - iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct ("Hswaps" $! op w with "Hw") as "[Hslot Hclose]".
      iApply (wp_rd_swapped _ _ _ _ _ Hc Hi with "Hc Hslot").
      iIntros (u Hu) "Hc Hslot". iDestruct ("Hclose" with "Hslot") as "Hw".
      iPoseProof ("Hcallbacks" $! fn q p u (swapped op) y x w with "[] [] Hq Hp Hw") as "Hcall";
        try done.
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hq & Hp & Hout)".
      by iApply ("Hnext" with "[$Ht $Ha $Hb $Hc $Hr $Hcheck $Hf] Hp Hq Hout").
    - iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
      iApply (wp_int_local _ _ _ _ _ Hc Hi with "Hc"). iIntros "Hc".
      iPoseProof ("Hcallbacks" $! fn p q i op x y w with "[] [] Hp Hq Hw") as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (v) "(Hp & Hq & Hout)".
      by iApply ("Hnext" with "[$Ht $Ha $Hb $Hc $Hr $Hcheck $Hf] Hp Hq Hout").
  Qed.

  (* The early reverse call records that it ran before control can
     reach the forward slot. Even a decline must suppress a retry. *)
  Lemma wps_rd_hit s f t p q i seen fn Φ :
    rd_layout f -> rd_armed f t p q i seen fn -∗
    (rd_armed f t p q i (rd_seen s seen) fn -∗
       WPs rd_call_stmt env s f {{ rd_blocks env f, Φ }}) -∗
    WPs Goto (rd_hit s) {{ rd_blocks env f, Φ }}.
  Proof.
    iIntros ((_ & _ & _ & _ & _ & Hc & _)) "Harmed Hnext".
    destruct s.
    - iApply (wps_goto _ _ _
        (Val (rd_checked f) <-{IntOp i32} rd_word true; rd_call_stmt env FirstReverse f)%E);
        first done. iNext.
      iDestruct "Harmed" as "(Hargs & Hr & Hc & Hf)".
      iPoseProof (forget_int _ _ _ _ Hc (i2v_bool_Some seen i32) with "Hc") as "Hc".
      iApply (wps_store _ _ _ (IntOp i32) with "Hc"); first done. iIntros (_) "Hc".
      by iApply ("Hnext" with "[$Hargs $Hr $Hc $Hf]").
    - iApply (wps_goto _ _ _ (rd_call_stmt env Forward f)); first done.
      iNext. by iApply "Hnext".
    - iApply (wps_goto _ _ _ (rd_call_stmt env LastReverse f)); first done.
      iNext. by iApply "Hnext".
  Qed.
End Calls.
