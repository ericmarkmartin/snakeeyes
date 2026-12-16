From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract ScalarStatus.
From SnakeEyes.CAPI Require Import Binding Stack Forward StackArgs Exception OptionalObject Status.
Require SnakeEyes.CAPI.ParseScalars.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition blocks params ls (temp : loc) (i : nat) (api probe : loc) : gmap label stmt :=
  let target := default NULL_loc (ls !! i) in
  (<["#0" := (Val temp) <-{IntOp i32} Call (Val api) (zip_with load_arg params ls);
      if{PtrOp, Some "#1"}: Call (Val probe) [] then Goto "#2" else Goto "#3"
   ]> $ <["#1" := (!{PtrOp} (Val target)) <-{IntOp i32} use{IntOp i32} (Val temp);
      Return (i2v 1 i32)
   ]> $ <["#2" := Return (i2v 0 i32)
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition checks params i local (fn : function) api probe :=
  one_local params local (it_layout i32) fn
    (λ ls temp, blocks params ls temp i api probe).

Definition denotes (v : val) n := val_to_Z v i32 = Some n.
Definition invoke (api : loc) (vs : list val) := Call (Val api) (Val <$> vs).

Section Binding.
  Context `{!refinedcG Σ}.

  (* The binding gives the pre-store cell to the body proof and awaits
     the value actually written by the corresponding Caesium statement. *)
  Definition put : binding Σ (loc * val) unit.
  Proof.
    refine {| run := λ a Φ, (a.1 ↦|it_layout i32| ∗
      (⌜has_layout_loc a.1 (it_layout i32)⌝ -∗ a.1 ↦ a.2 -∗ Φ tt))%I |}.
    iIntros ([p v] Φ Ψ) "[$ H] Hk". iIntros "Hl Hp". iApply "Hk". by iApply ("H" with "Hl Hp").
  Defined.

  Lemma put_int : ⊢ put_spec put denotes (ParseScalars.stored i32).
  Proof.
    iIntros "!>" (p old v z Hv) "[%Hl Hp]". iDestruct "Hp" as (prev Hz) "Hp".
    iSplitL "Hp"; first by iApply (forget_int _ _ _ _ Hl Hz with "Hp").
    iIntros "_ Hp". iSplit; first done. iExists v. by iFrame.
  Qed.

  Definition checked_api api probe :=
    checked (projected_binding (invoke api) id) (indicator_entry probe) pointer_test put denotes.

  Definition steps api probe p vs (Φ : val -> iProp Σ) :=
    run (checked_api api probe p) vs (λ b, Φ (i2v (bool_code b) i32)).

  Lemma wp_checked params local (i : nat) fn api probe client vs name p (Φ : val -> iProp Σ) :
    checks params i local fn api probe -> Forall2 well_typed vs params ->
    params !! i = Some (name,PtrOp) -> vs !! i = Some (val_of_loc p) ->
    fntbl_entry client fn -∗ steps api probe p vs Φ -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros (Hbody Hvs Hi Hdest) "Hfn H".
    iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
    iIntros (ls tmp Hlayout) "Hargs Htmp".
    destruct (pointer_at _ _ _ _ Hlayout Hi) as (a & Ha & Hla).
    rewrite /blocks Ha. set call := Call (Val api) (zip_with load_arg params ls).
    iApply wps_goto. { reflexivity. } iNext.
    wps_bind. iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs").
    iIntros "Hargs". iApply (wp_wand with "H"). iIntros (v) "[%Hv H]".
    destruct Hv as [z Hz]. have Hlen := val_to_Z_length _ _ _ Hz.
    iApply (wps_store _ _ _ (IntOp i32) with "Htmp"); first done.
    iIntros (Htmp) "Htmp". wps_bind.
    iApply (wp_wand with "H"). iIntros (flag) "H".
    iDestruct (pointer_choice with "H") as (ptr Hv) "[Ht H]".
    iApply (wps_if_ptr with "Ht"); first done.
    iDestruct "H" as "[[%Hnz H]|[-> H]]".
    - rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { reflexivity. } iNext.
      iPoseProof (forget_int _ _ _ _ Htmp Hz with "Htmp") as "Htmp".
      iApply wps_return. iFrame "Htmp H". by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
    - rewrite bool_decide_false; last by intros Hbad; apply Hbad.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext.
      iDestruct "H" as "[Hp Hput]".
      iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Ha Hdest with "Hargs") as "[Ha Hback]".
      wps_bind. iApply (wp_int_local _ _ _ _ _ Htmp Hz with "Htmp"). iIntros "Htmp".
      wps_bind. iApply (wp_ptr_local _ _ _ Hla with "Ha"). iIntros "Ha".
      iDestruct ("Hback" with "Ha") as "Hargs".
      iPoseProof (forget_int _ _ _ _ Htmp Hz with "Htmp") as "Htmp".
      iApply (wps_store _ _ _ (IntOp i32) with "Hp"); first done.
      iIntros (Hp) "Hp". iPoseProof ("Hput" with "[] Hp") as "H"; first done.
      iApply wps_return. iFrame "Htmp H". by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
  Qed.
End Binding.

Section Contract.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  (* The wrapper checks the indicator in the post-call world. The
     permission to test its borrowed exception type is independent of
     ownership of the output integer. *)
  Lemma to_steps api probe p vs w current (out : api_result Z E) sentinel
      (Φ : val -> iProp Σ) (R : iProp Σ) :
    occurred_spec runtime exception_type probe -∗ test_indicator runtime exception_type -∗
    WP invoke api vs {{ v, ⌜denotes v (encode_result id sentinel out).1⌝ ∗
      ParseScalars.stored i32 p current ∗ runtime w (pending out) ∗ R }} -∗
    (ParseScalars.stored i32 p (encode_result id current out).1 -∗
      runtime w (pending out) -∗ R -∗ Φ (i2v (bool_code (ok out)) i32)) -∗
    steps api probe p vs Φ.
  Proof.
    iIntros "Hprobe Htest H Hk".
    iPoseProof (test_occurred runtime exception_type probe with "Hprobe Htest") as "Hprobe".
    iPoseProof (run_checked (projected_binding (invoke api) id)
      (indicator_entry probe) pointer_test put denotes runtime (ParseScalars.stored i32)
      p vs w current out sentinel R with "Hprobe [] H") as "H"; first iApply put_int.
    iApply (run_wand with "H"). iIntros (b) "(-> & Hp & Hw & HR)".
    by iApply ("Hk" with "Hp Hw HR").
  Qed.
End Contract.
