From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result SysArgv.
From SnakeEyes.CAPI Require Import Nullary Forward SysArgv.
From SnakeEyes.Examples.SysArgv Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : argv_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗
    default_api m runtime api -∗ default_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v p n input w Hsafe) "Hp Hw".
    iPoseProof ("Hapi" $! v p n input w with "[//] Hp Hw") as "Hcall".
    destruct Hsafe as [Hv _].
    iApply (wp_forward_void [("argc", IntOp i32); ("argv", PtrOp)] client api
      [v; val_of_loc p.1] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_set_ex client api :
    fntbl_entry client (impl_client_set_ex api) -∗
    explicit_api m runtime api -∗ explicit_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v p flag n k input w Hsafe) "Hp Hw".
    iPoseProof ("Hapi" $! v p flag n k input w with "[//] Hp Hw") as "Hcall".
    destruct Hsafe as [Hv [Hflag _]].
    iApply (wp_forward_void [("argc", IntOp i32); ("argv", PtrOp); ("update", IntOp i32)]
      client api [v; val_of_loc p.1; flag] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_reset client api w :
    returning m (Explicit false) [] w ->
    fntbl_entry client (impl_client_reset api) -∗
    explicit_api m runtime api -∗ runtime w None -∗
    WP Call (Val client) [] {{ _, ∃ after,
      ⌜install m [] w (Returned tt) after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hsafe) "Hfn Hapi Hw". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (wp_reset_call m runtime api w Hsafe with "Hapi Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "Hv".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return. done.
  Qed.
End Clients.
