From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Indexed WideText.
From SnakeEyes.CPython Require Import DiagnosticCall WideCharNul
  FromWideWord FromWideScanFrame FromWideScanBranch FromWideScanLoop
  FromWideFrame FromWideGuard FromWideSize FromWideShortcut FromWideMaximum.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_regular (s : text) :=
  match s with [] => False | c :: rest => fw_hit c rest = false end.

Section Entry.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition fw_build e r p s Φ :=
    (∀ f, fw_args f p (character_count s) -∗ fw_measured f s -∗ p ↦ units Wide s -∗
      WPs Goto "#5" {{ fw_blocks e r f, fw_post f (λ v, p ↦ units Wide s ∗ Φ v) }})%I.

  Definition fw_request e r p s Φ :=
    match s with
    | [] => (WP Call (Val (fw_empty e)) [] {{ Φ }})%I
    | c :: rest =>
        if fw_hit c rest then (WP Call (Val (fw_latin e)) [Val (i2v c u8)] {{ Φ }})%I
        else match wide_first_bad s with
        | Some bad => fw_range e bad (Φ (val_of_loc NULL_loc))
        | None => fw_build e r p s Φ
        end
    end.

  Lemma wps_fw_request e r f p n s Φ :
    Forall (readable r) s ->
    fntbl_entry (fw_max e) (fw_scanner e r) -∗ fw_args f p (character_count s) -∗
    fw_space f -∗ source p n (Some s) -∗ fw_request e r p s Φ -∗
    WPs Goto "#2" {{ fw_blocks e r f, fw_post f (λ v, source p n (Some s) ∗ Φ v) }}.
  Proof.
    iIntros (Hfit) "Hfn Hargs Hspace Hsrc Hnext".
    iApply (wps_fw_empty with "Hargs Hspace").
    destruct s as [|c rest].
    - iApply (wp_wand with "Hnext"). by iIntros (v) "$".
    - iIntros "Hargs Hspace".
      iDestruct (fw_unpack with "Hsrc") as "([%Hp %Htyped] & Hsrc & Hback)".
      inversion Hfit as [|? ? Hc _]; subst.
      iApply (wps_fw_hit _ _ _ _ _ _ _ Hp Hc with "Hargs Hsrc"). iIntros "Hargs Hsrc".
      rewrite /fw_request. destruct (fw_hit c rest) eqn:Hhit.
      + have Htype := proj1 Hc.
        have [-> [Hu _]] := fw_hit_ok _ _ Htype Hhit.
        iApply (wps_fw_latin _ _ _ _ _ _ Hp Htype Hu with "Hargs Hspace Hsrc").
        iIntros "Hsrc". iApply (wp_wand with "Hnext"). iIntros (v) "$". by iApply "Hback".
      + iApply (wps_fw_maximum _ _ _ _ (c :: rest) _ ltac:(discriminate) Hp Hfit
          with "Hfn Hargs Hspace Hsrc").
        rewrite /fw_assessed. destruct (wide_first_bad (c :: rest)) as [bad|].
        * iApply (fw_checked_wand e (Some bad) with "Hnext"). iIntros "$ Hsrc".
          by iApply "Hback".
        * iIntros "Hargs Hsrc Hm". iApply (wps_wand with "(Hnext Hargs Hm Hsrc)").
          iIntros (v) "($ & $ & $ & Hsrc & $)". by iApply "Hback".
  Qed.

  Definition fw_input e r p n input Φ :=
    match input with
    | None => if n =? 0 then fw_request e r p [] Φ
              else (WP internal_error (fw_bad e) (fw_file e) (i2v 2012 i32)
                {{ _, Φ (val_of_loc NULL_loc) }})%I
    | Some s => fw_request e r p s Φ
    end.

  (* NULL with count zero bypasses both wcslen and the scanner. In each
     branch the caller recovers its exact input, including any sentinel. *)
  Theorem wp_from_entry e r api p v n input Φ :
    val_to_Z v i64 = Some n -> input_ok input n ->
    Forall (readable r) (default [] input) ->
    fntbl_entry api (fw_export e r) -∗ fntbl_entry (fw_max e) (fw_scanner e r) -∗
    wcslen_spec (fw_size e) -∗ source p n input -∗ fw_input e r p n input Φ -∗
    WP call_index api p v {{ v, source p n input ∗ Φ v }}.
  Proof.
    iIntros (Hv Hok Hfit) "Hfn Hscan Hstrlen Hsrc Hnext".
    iDestruct (fw_guard with "Hsrc") as "[%Hguard #Htest]".
    iApply (wp_from_frame _ _ _ _ _ _ _ Hv with "Hfn"). iIntros (f) "Hargs Hspace".
    iApply (wps_fw_guard with "Htest Hargs Hspace"). rewrite Hguard /fw_input.
    destruct input as [s|].
    - iIntros "Hargs Hspace". iApply (wps_fw_length _ _ _ _ _ _ _ Hok with "Hstrlen Hargs Hsrc").
      iIntros "Hargs Hsrc". by iApply (wps_fw_request _ _ _ _ _ _ _ Hfit
        with "Hscan Hargs Hspace Hsrc Hnext").
    - destruct (Z.eqb_spec n 0) as [->|Hbad].
      + iIntros "[Ha Hn] Hspace". iApply (wps_fw_length_test with "Hn"). iIntros "Hn".
        fw_jump r. iApply (wps_fw_empty _ _ _ p 0 with "[$Ha $Hn] Hspace").
        iApply (wp_wand with "Hnext"). by iIntros (v') "$".
      + iApply (wp_wand with "Hnext"). by iIntros (v') "$".
  Qed.
End Entry.
