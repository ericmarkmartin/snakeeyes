From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack OptionalObject.
Local Open Scope list_scope.
Local Open Scope string_scope.

(* A pointer-valued guard can report a pending exception. Return null
   on the non-null path. Otherwise pass the original argument to the
   second call, with any resources produced by the first. *)
Definition guarded_blocks (gate next a : loc) : gmap label stmt :=
  (<["#0" := if{PtrOp, Some "#1"}: Call (Val gate) [@{expr} use{PtrOp} (Val a)]
       then Goto "#2" else Goto "#3"
   ]> $ <["#1" := Return (Call (Val next) [@{expr} use{PtrOp} (Val a)])
   ]> $ <["#2" := Return (NULL)
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition guarded arg fn gate next :=
  f_args fn = [(arg,void*)] /\ f_local_vars fn = [] /\ f_init fn = "#0" /\
  ∀ a, pointer_blocks fn arg a = guarded_blocks gate next a.

Section Body.
  Context `{!refinedcG Σ}.
  Variable gate next p : loc.
  Variable Φ : val -> iProp Σ.
  Definition if_clear : iProp Σ :=
    (WP call_ptr gate p {{ v,
      (pointer_test v true ∗ Φ (val_of_loc NULL_loc)) ∨
      (pointer_test v false ∗ WP call_ptr next p {{ Φ }}) }})%I.

  Lemma wp_then_clear arg fn client :
    guarded arg fn gate next ->
    fntbl_entry client fn -∗ if_clear -∗ WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros ((Ha & Hlocal & Hinit & Hblocks)) "Hfn H".
    iApply (wp_pointer_blocks arg fn client p Φ Ha Hlocal Hinit with "Hfn").
    iIntros (a Hl) "Ha". rewrite (Hblocks a) /guarded_blocks.
    iApply wps_goto. { reflexivity. } iNext. wps_bind.
    iApply (wp_call_pointer gate a p _ Hl with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct (pointer_choice with "H") as (ptr Hv) "[Ht H]".
    iApply (wps_if_ptr with "Ht"); first done.
    iDestruct "H" as "[[%Hnz H]|[-> H]]".
    - rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
    - rewrite bool_decide_false; last by intros Hbad; apply Hbad.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext. wps_bind.
      iApply (wp_call_pointer next a p _ Hl with "Ha"). iIntros "Ha".
      iApply (wp_wand with "H"). iIntros (z) "H".
      iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.
End Body.
