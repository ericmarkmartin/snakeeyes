From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Preconfiguration.
From SnakeEyes.Iris Require Import Preconfiguration.
From SnakeEyes.CAPI Require Import Unary Binary Stack Forward Metadata Preconfiguration.
From SnakeEyes.Examples.Preconfiguration Require Import Code.
Local Open Scope string_scope.

Definition setter which :=
  match which with SetProgram => impl_client_program | SetHome => impl_client_home end.
Definition copy which :=
  match which with SetProgram => impl_client_program_copy | SetHome => impl_client_home_copy end.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable permission : iProp Σ.
  Variable frame : paths -> loc -> loc -> iProp Σ.
  Variable duplicate : selection -> paths -> text -> iProp Σ.
  Let configured := protected frame.
  Let put_api := set_api permission frame duplicate.
  Let reserve := space duplicate.

  Lemma wp_set which client put :
    fntbl_entry client (setter which put) -∗ put_api which put -∗ put_api which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p input settings) "Hphase Hstate Hp Hspace".
    iPoseProof ("Hapi" $! p input settings with "Hphase Hstate Hp Hspace") as "H".
    destruct which;
      iApply (wp_forward_void [("receiver", PtrOp)] client put [val_of_loc p.1] with "Hfn H");
      [check_forwarder|check_arguments|check_forwarder|check_arguments].
  Qed.

  Lemma wp_copy which client put get p input settings :
    fntbl_entry client (copy which get put) -∗ put_api which put -∗
    path_api configured (key which) get -∗ permission -∗ configured settings -∗
    source p input -∗ reserve which input settings -∗
    WP call_ptr client p.1 {{ copy_post permission frame which p input settings }}.
  Proof.
    iIntros "Hfn Hput Hget Hphase Hstate Hp Hspace".
    iPoseProof (wp_readback permission frame duplicate which put get p input settings
      with "Hput Hget Hphase Hstate Hp Hspace") as "H".
    destruct which; iApply (wp_after_unary with "Hfn H"); by iIntros (v) "$".
  Qed.

  Corollary wp_distinct which client put get p data settings :
    data <> [] ->
    fntbl_entry client (copy which get put) -∗ put_api which put -∗
    path_api configured (key which) get -∗ permission -∗ configured settings -∗
    source (p,1%Qp) (Some data) -∗ reserve which (Some data) settings -∗
    WP call_ptr client p {{ v,
      (∃ r, ⌜val_to_loc v = Some r ∧ CAPI.Preconfiguration.disjoint p (length (words data)) r (length (words data))⌝) ∗
      permission ∗ configured (Runtime.Preconfiguration.set which (Some data) settings) ∗ source (p,1%Qp) (Some data) }}.
  Proof.
    iIntros (Hnz) "Hfn Hput Hget Hphase Hstate Hp Hspace".
    iPoseProof (wp_copy which client put get (p,1%Qp) (Some data) settings
      with "Hfn Hput Hget Hphase Hstate Hp Hspace") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    by iApply (copied_storage _ _ _ _ _ _ _ Hnz with "H").
  Qed.

  Theorem wp_configure second client put next get p q a b settings :
    fntbl_entry client (impl_client_configure get put next) -∗
    put_api SetProgram put -∗ put_api second next -∗ path_api configured ProgramName get -∗
    permission -∗ configured settings -∗ source p a -∗ source q b -∗
    reserve SetProgram a settings -∗ reserve second b (Runtime.Preconfiguration.set SetProgram a settings) -∗
    WP call_pair client p.1 q.1
      {{ pair_result permission frame second p q a b settings }}.
  Proof.
    iIntros "Hfn Hput Hnext Hget Hphase Hstate Hp Hq Hfirst Hsecond".
    iPoseProof (wp_pair_calls permission frame duplicate second put next get p q a b settings
      with "Hput Hnext Hget Hphase Hstate Hp Hq Hfirst Hsecond") as "H".
    iApply (wp_pair with "Hfn"). iIntros (x y blocks Hx Hy) "Hx Hy".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hy with "Hy"). iIntros "Hy".
    iApply (wp_wand with "H"). iIntros (v') "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "H"). iIntros (result) "H".
    iApply wps_return. iFrame "H". iSplitL "Hx".
    - by iApply (forget_pointer with "Hx").
    - by iApply (forget_pointer with "Hy").
  Qed.

  Corollary wp_replace client put get p q a b settings :
    fntbl_entry client (impl_client_replace get put) -∗
    put_api SetProgram put -∗ path_api configured ProgramName get -∗
    permission -∗ configured settings -∗ source p a -∗ source q b -∗
    reserve SetProgram a settings -∗ reserve SetProgram b (Runtime.Preconfiguration.set SetProgram a settings) -∗
    WP call_pair client p.1 q.1
      {{ pair_result permission frame SetProgram p q a b settings }}.
  Proof.
    iIntros "Hfn #Hput Hget Hphase Hstate Hp Hq Hfirst Hsecond".
    by iApply (wp_configure SetProgram client put put get p q a b settings
      with "Hfn Hput Hput Hget Hphase Hstate Hp Hq Hfirst Hsecond").
  Qed.
End Clients.
