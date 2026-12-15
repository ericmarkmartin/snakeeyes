From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import CheckCallCode.

Local Open Scope string_scope.

Record check_symbols := {
  ck_system : loc;
  ck_missing_fn : loc;
  ck_missing_text : loc;
  ck_unexpected_fn : loc;
  ck_unexpected_text : loc;
  ck_drop : loc;
  ck_occurred : loc;
  ck_report_missing_fn : loc;
  ck_report_missing_text : loc;
  ck_report_unexpected_fn : loc;
  ck_report_unexpected_text : loc
}.

Definition check_body env :=
  impl__Py_CheckFunctionResult (ck_system env) (ck_missing_fn env) (ck_missing_text env)
    (ck_unexpected_fn env) (ck_unexpected_text env) (ck_drop env) (ck_occurred env)
    (ck_report_missing_fn env) (ck_report_missing_text env)
    (ck_report_unexpected_fn env) (ck_report_unexpected_text env).

Definition check_call (api t fn : loc) (v : val) (source : loc) :=
  Call (Val api) [Val t; Val fn; Val v; Val source].

Definition check_blocks env (a b c d : loc) :=
  subst_stmt [("tstate", val_of_loc a); ("callable", val_of_loc b);
    ("result", val_of_loc c); ("where", val_of_loc d)] <$> f_code (check_body env).

Ltac check_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition check_post a b c d (Φ : val -> iProp Σ) r : iProp Σ :=
    (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ d ↦|void*| ∗ Φ r)%I.

  Lemma wp_check_frame api env t fn v p source (Φ : val -> iProp Σ) :
    val_to_loc v = Some p ->
    fntbl_entry api (check_body env) -∗
    (∀ a b c d, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      ⌜has_layout_loc c void*⌝ -∗ ⌜has_layout_loc d void*⌝ -∗
      a ↦ val_of_loc t -∗ b ↦ val_of_loc fn -∗ c ↦ v -∗ d ↦ val_of_loc source -∗
      WPs Goto "#0" {{ check_blocks env a b c d, check_post a b c d Φ }}) -∗
    WP check_call api t fn v source {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc t; val_of_loc fn; v; val_of_loc source] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_loc_length v (ex_intro _ _ Hv)).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst. inversion Hdx; subst.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
      iExists (check_post a b c d Φ). iSplitL.
      + by iApply ("Hbody" with "[] [] [] [] Ha Hb Hc Hd").
      + iIntros (r) "(Ha & Hb & Hc & Hd & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
