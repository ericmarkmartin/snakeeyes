From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListShiftOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* list_extend_fast and _PyTuple_FromArray share these three blocks after
   stack substitution. The entry and exit code and the destination storage
   differ. Check these equations against each generated function. *)
Record copy_frame := CopyFrame {
  cf_src : loc; cf_dst : loc; cf_i : loc; cf_n : loc; cf_obj : loc
}.

Definition copy_code (blocks : gmap string stmt) f (retain : loc) :=
  blocks !! "#3" = Some
    (if{IntOp i32, None}: (use{IntOp i64} (Val (cf_i f))) <{IntOp i64, IntOp i64, i32}
      (use{IntOp i64} (Val (cf_n f))) then Goto "#4" else Goto "#5")%E /\
  blocks !! "#4" = Some
    ((Val (cf_obj f)) <-{PtrOp}
       use{PtrOp} ((!{PtrOp} (Val (cf_src f))) at_offset{void*, PtrOp, IntOp i64}
         (use{IntOp i64} (Val (cf_i f)))) ;
     (!{PtrOp} (Val (cf_dst f))) at_offset{void*, PtrOp, IntOp i64}
       (use{IntOp i64} (Val (cf_i f))) <-{PtrOp}
       Call (Val retain) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val (cf_obj f))) ] ;
     Goto "__cerb_continue0")%E /\
  blocks !! "__cerb_continue0" = Some
    ((Val (cf_i f)) <-{IntOp i64}
       (use{IntOp i64} (Val (cf_i f))) +{IntOp i64, IntOp i64} (i2v 1 i64) ;
     Goto "#3")%E.

Section Copy.
  Context `{!refinedcG Σ}.
  Variable blocks : gmap string stmt.
  Variable f : copy_frame.
  Variable retain : loc.
  Hypothesis Hcode : copy_code blocks f retain.

  Definition copy_scratch :=
    (cf_i f ↦|it_layout i64| ∗ cf_obj f ↦|void*| ∗ cf_dst f ↦|void*| ∗ cf_src f ↦|void*|)%I.

  (* Initializing the next pointer-sized cell extends the prefix. This
     interface also applies to an inline array with no allocator ticket. *)
  Definition copy_destination (dst : loc) n (initialized : list loc -> iProp Σ) : Prop :=
    ∀ pre (y : loc), Z.of_nat (length pre) < n ->
      initialized pre -∗ (dst offset{void*}ₗ length pre) ↦|void*| ∗
        ((dst offset{void*}ₗ length pre) ↦ val_of_loc y -∗ initialized (pre ++ [y])%list).

  Fixpoint copy_refs (items : list loc) (R : iProp Σ) : iProp Σ :=
    match items with
    | [] => R
    | y :: rest => WP call_ptr retain y
        {{ v, ⌜v = val_of_loc y⌝ ∗ copy_refs rest R }}
    end%I.

  Lemma wps_copy_test j n Φ :
    number (cf_i f) j -∗ number (cf_n f) n -∗
    (number (cf_i f) j -∗ number (cf_n f) n -∗
      WPs Goto (if bool_decide (j < n) then "#4" else "#5")
        {{ blocks, Φ }}) -∗
    WPs Goto "#3" {{ blocks, Φ }}.
  Proof.
    iIntros "Hj Hn Hnext". iDestruct "Hj" as (v [Hj Hv]) "Hj".
    iDestruct "Hn" as (u [Hn Hu]) "Hn".
    iApply wps_goto; first exact (proj1 Hcode). iNext. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hj Hv with "Hj"). iIntros "Hj".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hn Hu with "Hn"). iIntros "Hn".
    iApply (wp_int_lt _ _ _ j n); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (j < n)); iApply ("Hnext" with "[Hj] [Hn]");
      [iExists v|iExists u|iExists v|iExists u]; by iFrame.
  Qed.

  Variable dst : loc.
  Variable n : Z.
  Variable initialized : list loc -> iProp Σ.
  Hypothesis Hdst : copy_destination dst n initialized.

  Lemma wps_copy_step pre src frac ys y (R : iProp Σ) Φ :
    Z.of_nat (length pre) < n -> Z.of_nat (length pre) < max_int i64 ->
    ys !! length pre = Some y ->
    pointer_word (cf_src f) src -∗ pointer_word (cf_dst f) dst -∗
    number (cf_i f) (length pre) -∗ cf_obj f ↦|void*| -∗
    pointer_array src frac ys -∗ initialized pre -∗
    WP call_ptr retain y {{ v, ⌜v = val_of_loc y⌝ ∗ R }} -∗
    (pointer_word (cf_src f) src -∗ pointer_word (cf_dst f) dst -∗
     number (cf_i f) (Z.of_nat (length pre)+1) -∗ cf_obj f ↦|void*| -∗
     pointer_array src frac ys -∗ initialized (pre ++ [y])%list -∗
     R -∗ WPs Goto "#3" {{ blocks, Φ }}) -∗
    WPs Goto "#4" {{ blocks, Φ }}.
  Proof.
    iIntros (Hroom Hlt Hindex) "[%Hs Hs] [%Hd Hd] Hi Ho Hsrc Hdst Hcall Hnext".
    iAssert (loc_in_bounds (src offset{void*}ₗ length pre) 0) as "#Bs".
    { iDestruct (pointer_array_cell _ _ _ _ _ Hindex with "Hsrc") as "(_ & Hslot & _)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hslot"). }
    iDestruct (Hdst _ y Hroom with "Hdst") as "[Hgap Hback]".
    iAssert (loc_in_bounds (dst offset{void*}ₗ length pre) 0) as "#Bd".
    { iDestruct "Hgap" as (u _ _) "Hu". by iApply (heap_mapsto_loc_in_bounds_0 with "Hu"). }
    iApply wps_goto; first exact (proj1 (proj2 Hcode)). iNext. wps_bind.
    set source := ((!{PtrOp} (Val (cf_src f))) at_offset{void*, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (cf_i f))))%E. wp_bind. subst source.
    iApply (wp_slot_address _ _ _ _ _ Hs with "Bs Hs Hi"). iIntros "Hs Hi".
    iApply (wp_pointer_array_read _ _ _ _ _ _ Hindex with "Hsrc"). iIntros "Hsrc".
    iApply (wps_store _ _ _ PtrOp with "Ho"); first apply val_of_loc_n_length.
    iIntros (Ho) "Ho". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local (cf_obj f) y Ho) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iApply ("Hcast" with "Ho"). iIntros "Ho".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> HR]".
    iPoseProof (forget_pointer _ _ Ho with "Ho") as "Ho".
    set vy := val_of_loc y. wps_bind.
    iApply (wp_slot_address _ _ _ _ _ Hd with "Bd Hd Hi"). iIntros "Hd Hi".
    iApply (wps_store _ _ _ PtrOp with "Hgap"); first apply val_of_loc_n_length.
    iIntros "_ Hgap". iApply wps_goto; first exact (proj2 (proj2 Hcode)). iNext.
    iDestruct "Hi" as (iv [Hi Hiv]) "Hi".
    iApply (wps_increment _ _ _ _ _ _ _ Hi Hiv Hlt ltac:(done) with "Hi").
    iIntros (iv' Hiv') "Hi".
    iApply ("Hnext" with "[$Hs] [$Hd] [Hi] Ho Hsrc (Hback Hgap) HR"); try done.
    iExists iv'. by iFrame.
  Qed.

  (* The source array remains readable while the destination grows its
     initialized prefix one cell per successful _Py_NewRef call. *)
  Theorem wps_copy_loop pre pending src frac R Φ :
    n ≤ max_int i64 -> n = Z.of_nat (length (pre ++ pending)) ->
    pointer_word (cf_src f) src -∗ pointer_word (cf_dst f) dst -∗
    number (cf_i f) (length pre) -∗ number (cf_n f) n -∗ cf_obj f ↦|void*| -∗
    pointer_array src frac (pre ++ pending) -∗ initialized pre -∗
    copy_refs pending R -∗
    (copy_scratch -∗ number (cf_n f) n -∗ pointer_array src frac (pre ++ pending) -∗
     initialized (pre ++ pending)%list -∗ R -∗ WPs Goto "#5" {{ blocks, Φ }}) -∗
    WPs Goto "#3" {{ blocks, Φ }}.
  Proof.
    intros Hfit. revert pre.
    induction pending as [|y pending IH]; intros pre Hlen;
      iIntros "Hs Hd Hi Hn Ho Hsrc Hdst Hrefs Hnext";
      iApply (wps_copy_test with "Hi Hn"); iIntros "Hi Hn".
    - rewrite app_nil_r in Hlen. rewrite bool_decide_false; last lia.
      iPoseProof (number_layout with "Hi") as "Hi".
      iPoseProof (forget_word with "Hs") as "Hs". iPoseProof (forget_word with "Hd") as "Hd".
      iEval (rewrite app_nil_r) in "Hsrc Hnext".
      by iApply ("Hnext" with "[$Hi $Ho $Hd $Hs] Hn Hsrc Hdst Hrefs").
    - have Hj : Z.of_nat (length pre) < n by rewrite length_app length_cons in Hlen; lia.
      rewrite bool_decide_true; last done.
      have Hy : (pre ++ y :: pending)%list !! length pre = Some y.
      { by rewrite lookup_app_r // Nat.sub_diag. }
      iApply (wps_copy_step pre src frac (pre ++ y :: pending) y
        (copy_refs pending R) Φ Hj ltac:(lia) Hy with "Hs Hd Hi Ho Hsrc Hdst Hrefs").
      iIntros "Hs Hd Hi Ho Hsrc Hdst Hrefs".
      have Hnew : n = Z.of_nat (length ((pre ++ [y]) ++ pending)) by rewrite -app_assoc.
      iApply (IH _ Hnew with "Hs Hd [Hi] Hn Ho [Hsrc] Hdst Hrefs [Hnext]").
      + by rewrite length_app /= Nat2Z.inj_add.
      + by rewrite -app_assoc.
      + by rewrite -app_assoc.
  Qed.
End Copy.
