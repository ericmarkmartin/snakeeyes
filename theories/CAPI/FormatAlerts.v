From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects FormattedErrors UnicodeFormat.
From SnakeEyes.Iris Require Import Contract MessageProduction.
Require SnakeEyes.Iris.MessageError SnakeEyes.Iris.MessageWarning SnakeEyes.Iris.Reference.
From SnakeEyes.CAPI Require Import Binding Exception Status Reference Ssize Raise
  Forward Vararg BuildInput BuildCall FormatArgs UnicodeFormat.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

Definition error_call (api : loc) (a : loc * format_arg * list val) :=
  Call (Val api) (Val a.1.1 :: Val a.1.2.1 :: (Val <$> a.2)).
Definition list_call (api : loc) (a : loc * format_arg * loc) :=
  Call (Val api) [Val a.1.1; Val a.1.2.1; Val a.2].
Definition warning_call (api : loc) (a : loc * val * format_arg * list val) :=
  Call (Val api) (Val a.1.1.1 :: Val a.1.1.2 :: Val a.1.2.1 :: (Val <$> a.2)).

Section Alerts.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode : loc -> O -> iProp Σ.
  Variable em : error_format W O E.
  Variable wm : warning_format W O E.
  Local Notation borrowed := (loans receiver unicode).

  Definition present h cls := live_argument receiver h (Some cls).
  Definition direct ks := BuildCall.physical (Σ:=Σ) (args (O:=O)) ks.
  Definition given ks := inputs fmt (direct ks) borrowed.
  Definition error_api ks api :=
    MessageError.spec em runtime present fmt (direct ks) borrowed (operation m)
      (null_binding (error_call api)).
  Definition cursor_api project api :=
    MessageError.spec em runtime present fmt (BuildCall.cursor args project) borrowed (operation m)
      (null_binding (list_call api)).
  Definition warning_api which ks api :=
    MessageWarning.spec wm which runtime (live_argument receiver) index_value fmt (direct ks)
      borrowed (operation m) (int_binding status_code (warning_call api)).

  Lemma wp_error ks client entry h name names :
    length names = length ks -> forwards ((h,PtrOp) :: params name names ks) entry ->
    fntbl_entry client (forwarder ((h,PtrOp) :: params name names ks) entry) -∗
    error_api ks entry -∗ error_api ks client.
  Proof.
    iIntros (Hlen Hforward) "#Hfn #Hapi !>". iIntros (p f vs cls x saved w) "Hcls Hin Hw".
    iDestruct "Hin" as "(Hf & %Hvs & Hin)".
    iApply (wp_forward ((h,PtrOp) :: params name names ks) client entry
      (val_of_loc p :: val_of_loc f.1 :: vs) _ Hforward with "Hfn").
    - destruct Hvs as [Hks Hargs]. do 2 (constructor; first apply pointer_arg).
      by eapply all_typed; eauto.
    - iApply ("Hapi" $! p f vs cls x saved w with "Hcls [Hf Hin] Hw"). by iFrame.
  Qed.

  Lemma wp_cursor project client entry h name values :
    forwards [(h,PtrOp);(name,PtrOp);(values,PtrOp)] entry ->
    fntbl_entry client (forwarder [(h,PtrOp);(name,PtrOp);(values,PtrOp)] entry) -∗
    cursor_api project entry -∗ cursor_api project client.
  Proof.
    iIntros (Hforward) "#Hfn #Hapi !>". iIntros (p f cursor cls x saved w) "Hcls Hin Hw".
    iApply (wp_forward [(h,PtrOp);(name,PtrOp);(values,PtrOp)] client entry
      [val_of_loc p; val_of_loc f.1; val_of_loc cursor] _ Hforward with "Hfn").
    - check_arguments.
    - by iApply ("Hapi" with "Hcls Hin Hw").
  Qed.

  Lemma wp_warn which ks client entry h n name names :
    let ps := (h,PtrOp) :: (n,IntOp ssize_t) :: params name names ks in
    length names = length ks -> forwards ps entry ->
    fntbl_entry client (forwarder ps entry) -∗
    warning_api which ks entry -∗ warning_api which ks client.
  Proof.
    intros ps. iIntros (Hlen Hforward) "#Hfn #Hapi !>". iIntros (p v f vs first level x w Hv)
      "Hfirst Hin Hw".
    iDestruct "Hin" as "(Hf & %Hvs & Hin)".
    iApply (wp_forward ps client entry (val_of_loc p :: v :: val_of_loc f.1 :: vs)
      _ Hforward with "Hfn").
    - destruct Hvs as [Hks Hargs]. constructor; first apply pointer_arg.
      constructor; first by eapply Forward.integer_arg; exact (proj1 Hv).
      constructor; first apply pointer_arg. by eapply all_typed; eauto.
    - iApply ("Hapi" $! p v f vs first level x w with "[//] Hfirst [Hf Hin] Hw"). by iFrame.
  Qed.

  Variable owned_error : loc -> E -> iProp Σ.
  Definition captured ks :=
    MessageError.captured em runtime present fmt (direct ks) borrowed (operation m)
      (Iris.Reference.optional_owned pointer_value owned_error).

  Lemma wp_capture_calls ks entry take h f vs cls x saved w :
    error_api ks entry -∗ get_raised_spec runtime owned_error take -∗
    present h cls -∗ given ks f vs x -∗ runtime w saved -∗
    WP error_call entry (h,f,vs) {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val take) [] {{ captured ks h f vs cls x saved w }} }}.
  Proof.
    iIntros "Hentry Htake Hcls Hin Hw".
    iEval (rewrite get_raised_spec_equiv) in "Htake".
    iPoseProof (MessageError.take_error em runtime present fmt (direct ks) borrowed (operation m)
      (Iris.Reference.optional_owned pointer_value owned_error)
      (null_binding (error_call entry)) (projected_binding (λ _ : unit, Call (Val take) []) id)
      h f vs cls x saved w with "Hentry Htake Hcls Hin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (u) "[$ $]".
  Qed.

  Lemma wp_warning which ks entry h v f vs first level x w :
    index_value v level -> 0 < level -> allowed wm which first w ->
    warning_api which ks entry -∗ live_argument receiver h first -∗
    given ks f vs x -∗ runtime w None -∗
    WP warning_call entry (h,v,f,vs) {{ z, live_argument receiver h first ∗
      given ks f vs x ∗ status_post runtime (warn_message wm which first level (operation m x) w) z }}.
  Proof.
    iIntros (Hv Hl Ha) "#Hentry Hfirst Hin Hw".
    iPoseProof ("Hentry" $! h v f vs first level x w with "[] Hfirst Hin Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v') "H".
    iDestruct "H" as (out) "[Hv H]". iDestruct "H" as (after Hrun) "[[$ $] Hw]".
    iExists out,after. iSplit; first done. by rewrite int_result_equiv; iFrame.
  Qed.
End Alerts.
