From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Ssize PointerArray.
From SnakeEyes.CPython Require Import ReserveCells ArrayCopy TupleSlots ListReverseOps VectorOneFrame
  PrependMemory StackUnpackFrame StackUnpackTuple StackUnpackCopy StackUnpackSpace.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Start.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition su_running f t src k slot n array names :=
    (su_params f t src n k slot ∗ su_nkw f ↦|it_layout i64| ∗ su_max f ↦|it_layout i64| ∗
      pointer_word (su_names f) names ∗ pointer_word (su_stack f) array)%I.

  Definition su_positioned dict e t src k slot xs m Φ names :=
    (∀ f array bytes, su_running f t src k slot (length xs) array names -∗
      su_copy_vars f -∗ loc_in_bounds array 0 -∗ loc_in_bounds (su_kw_at array (length xs)) 0 -∗
      pp_ticket token (array offset{void*}ₗ (-1)) (length xs + m) -∗
      oa_scratch (array offset{void*}ₗ (-1)) bytes -∗ pointer_array array 1 xs -∗
      inline_space (su_kw_at array (length xs)) m -∗
      WPs Goto "#6" {{ su_blocks dict e f, su_post f Φ }})%I.

  (* The positional input loan is returned before querying the first
     keyword. The new copies, the unused prefix and the uninitialized
     keyword cells are independent of that loan. *)
  Lemma wps_su_start dict e t src k slot xs m Φ names q :
    pointer_array src q xs -∗
    copy_refs (su_retain e) xs (pointer_array src q xs -∗
      su_positioned dict e t src k slot xs m Φ names) -∗
    su_start token dict e t src k slot (length xs) m Φ names.
  Proof.
    iIntros "Hsrc Hcopy" (f base)
      "(Ht & Ha & Hn & Hk & Ho) Hm Hmax Hnames [%Hs Hs]
       (Hi & Hp & Hj & Htmp) Hticket Hheap".
    iDestruct (su_partition base (length xs) m with "Hheap") as
      "(#Hb & #Hkw & Hdst & Hvalues & Hword)".
    iDestruct "Hword" as (bytes) "Hword".
    su_jump. iApply (wps_slice_inc _ _ _ _ _ Hs with "Hb Hs"). iIntros "Hs".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hj"); first done.
    iIntros (Hj) "Hj".
    iEval (rewrite inline_start) in "Hdst".
    iApply (wps_su_pos_copy dict e f src (su_dst base) q [] xs _ _
      with "Ha [$Hs] [Hj] Hn Hsrc Hdst Hcopy"); first done.
    - iExists (i2v 0 i64). by iFrame.
    - iIntros "Ha Hs Hj Hn Hsrc Hdst Hnext".
      iSpecialize ("Hnext" with "Hsrc").
      iApply ("Hnext" $! f (su_dst base) bytes with
        "[Ht Ha Hn Hk Ho Hm Hmax Hnames Hs] [$Hi $Hp $Hj $Htmp] Hb Hkw [Hticket] [Hword] Hdst Hvalues").
      + by iFrame.
      + by rewrite su_prefix.
      + by rewrite su_prefix.
  Qed.
End Start.
