From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward StackArgs.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* A successful call initializes an integer output. The client copies
   it into a local before invoking a release callback. The callback
   can take ownership of the original cell and change its contents. *)
Definition blocks (params : list parameter) (ls : list loc) (temp : loc)
    (i j : nat) (api release : loc) : gmap label stmt :=
  let flag := default NULL_loc (ls !! i) in
  let target := default NULL_loc (ls !! j) in
  (<["#0" := if{IntOp i32, Some "#1"}: Call (Val api) (zip_with load_arg params ls)
              then Goto "#2" else Goto "#3"
   ]> $ <["#1" := Return (UnOp NegOp (IntOp i32) (i2v 1 i32))
   ]> $ <["#2" :=
        (Val temp) <-{IntOp i32} use{IntOp i32} (!{PtrOp} (Val flag));
        expr: Call (Val release) [@{expr} use{PtrOp} (Val target)];
        Return (use{IntOp i32} (Val temp))
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition reads_first params i j local (fn : function) api release :=
  one_local params local (it_layout i32) fn
    (λ ls temp, blocks params ls temp i j api release).

Ltac check_reads_first := check_local.

Section Snapshot.
  Context `{!refinedcG Σ}.
  Variable flag target release : loc.
  Variable Φ : val -> iProp Σ.

  Definition branch v :=
    ((⌜val_to_Z v i32 = Some 0⌝ ∗ Φ (i2v (-1) i32)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗
        WP (use{IntOp i32} (Val flag))%E {{ word,
          (∃ n, ⌜val_to_Z word i32 = Some n⌝) ∗
          WP Call (Val release) [Val target] {{ _, Φ word }} }}))%I.

  Lemma wp_read_release params i j local fn api client vs name dest :
    reads_first params i j local fn api release -> Forall2 well_typed vs params ->
    params !! i = Some (name,PtrOp) -> vs !! i = Some (val_of_loc flag) ->
    params !! j = Some (dest,PtrOp) -> vs !! j = Some (val_of_loc target) ->
    fntbl_entry client fn -∗ WP Call (Val api) (Val <$> vs) {{ branch }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros (Hbody Hvs Hi Hflag Hj Htarget) "Hfn H".
    iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
    iIntros (ls tmp Hlayout) "Hargs Htmp".
    destruct (pointer_at _ _ _ _ Hlayout Hi) as (a & Hpa & Hla).
    destruct (pointer_at _ _ _ _ Hlayout Hj) as (b & Hqb & Hlb).
    rewrite /blocks Hpa Hqb.
    set test := Call (Val api) (zip_with load_arg params ls).
    iApply wps_goto. { reflexivity. }
    iNext. wps_bind. iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs").
    iIntros "Hargs". iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[[%Hz H]|[%Hz H]]".
    + iApply wps_if; first exact Hz. simpl.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. iFrame "Htmp H". by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
    + iApply wps_if; first exact Hz. simpl.
      iApply wps_goto. { reflexivity. } iNext.
      iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Hpa Hflag with "Hargs") as "[Ha Hback]".
      wps_bind. wp_bind. iApply (wp_ptr_local _ _ _ Hla with "Ha"). iIntros "Ha".
      iDestruct ("Hback" with "Ha") as "Hargs".
      iApply (wp_wand with "H"). iIntros (word) "[Hn Hrelease]".
      iDestruct "Hn" as (n) "%Hn".
      iApply (wps_store _ _ _ (IntOp i32) with "Htmp"); first exact (val_to_Z_length _ _ _ Hn).
      iIntros (Htmp) "Htmp". wps_bind.
      iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Hqb Htarget with "Hargs") as "[Hb Hback]".
      iApply (wp_call_pointer _ _ _ _ Hlb with "Hb"). iIntros "Hb".
      iDestruct ("Hback" with "Hb") as "Hargs".
      iApply (wp_wand with "Hrelease"). iIntros (ignored) "Hret".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Htmp Hn with "Htmp"). iIntros "Htmp".
      iPoseProof (forget_int _ _ _ _ Htmp Hn with "Htmp") as "Htmp".
      iApply wps_return. iFrame "Htmp Hret". by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
  Qed.
End Snapshot.
