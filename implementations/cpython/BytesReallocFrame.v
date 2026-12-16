From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell InitFrame BytesNewFrame BytesReallocCode.
Require SnakeEyes.CPython.GCNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record br_symbols := BRSymbols {
  br_new : bytes_new_env; br_file : loc; br_start : loc; br_from : loc;
  br_size : loc; br_free : loc; br_realloc : loc; br_feature : loc;
  br_dec : loc; br_count : loc; br_type : loc; br_bad : loc; br_reset : loc
}.

Definition br_body e :=
  let d := br_new e in
  impl__PyBytes_Resize (bn_runtime d) (br_file e) (br_start e) (br_from e)
    (br_size e) (bn_oom d) (br_free e) (br_realloc e) (br_feature e) (br_dec e)
    (br_count e) (InitFrame.set_size (bn_init d)) (br_type e) (bn_size d) (br_bad e)
    (br_reset e) (bn_empty d) (bn_copy d) (bn_hash d).

(* In this non-debug, GIL-enabled build the two wrappers perform the
   same call. Check their translated code before sharing a proof. *)
Lemma br_same_reference helper :
  impl__Py_NewReferenceNoTotal helper = GCNewCode.impl__Py_NewReference helper.
Proof. done. Qed.

Record br_frame := BRFrame {
  br_pv : loc; br_length : loc; br_trace : loc; br_v : loc; br_data : loc;
  br_old : loc; br_sv : loc
}.

Definition br_blocks e s :=
  indexed_blocks (br_body e) "pv" "newsize" (br_pv s) (br_length s)
    [br_trace s; br_v s; br_data s; br_old s; br_sv s].

Ltac br_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_temps s :=
    (br_trace s ↦|void*| ∗ br_data s ↦|void*| ∗ br_sv s ↦|void*|)%I.

  Definition br_post s Φ r :=
    (br_pv s ↦|void*| ∗ br_length s ↦|it_layout i64| ∗ br_v s ↦|void*| ∗
      br_old s ↦|it_layout i64| ∗ br_temps s ∗ Φ r)%I.

  Lemma wp_br_frame api e pv iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (br_body e) -∗
    (∀ s, pointer_word (br_pv s) pv -∗ integer_field (br_length s) i64 n -∗
      br_v s ↦|void*| -∗ br_old s ↦|it_layout i64| -∗ br_temps s -∗
      WPs Goto "#0" {{ br_blocks e s, br_post s Φ }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hiv) "Hfn Hbody".
    iApply (wp_indexed_frame (br_body e) "pv" "newsize" _ _ _ _ _ eq_refl eq_refl Hiv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|t [|v [|d [|o [|c [|? ?]]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Ht & Hv & Hd & Ho & Hc & _)".
    set s := BRFrame a b t v d o c.
    iPoseProof ("Hbody" $! s with "[$Ha] [Hb] Hv Ho [$Ht $Hd $Hc]") as "Hdo".
    { done. } { iSplit; first done. iExists iv. by iFrame. }
    iApply (wps_wand with "Hdo"). iIntros (r) "(Ha & Hb & Hv & Ho & (Ht & Hd & Hc) & Hpost)".
    rewrite /indexed_post /indexed_locals /s /=. by iFrame.
  Qed.

  Lemma br_done s pv n p Φ r :
    pointer_word (br_pv s) pv -∗ integer_field (br_length s) i64 n -∗
    pointer_word (br_v s) p -∗ br_old s ↦|it_layout i64| -∗
    br_temps s -∗ Φ r -∗ br_post s Φ r.
  Proof.
    iIntros "Ha Hb Hv Ho Ht Hr". rewrite /br_post. iFrame "Ho Ht Hr".
    iPoseProof (forget_word with "Ha") as "$". iPoseProof (forget_word with "Hv") as "$".
    by iApply (forget_integer with "Hb").
  Qed.
End Frame.
