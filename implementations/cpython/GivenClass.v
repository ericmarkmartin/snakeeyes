From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe TypeChecks GivenFields
  GivenDispatch.

Local Open Scope string_scope.

Section ClassTarget.
  Context `{!refinedcG Σ}.

  (* An instance is replaced with its class in the argument slot only.
     The original object and its reference count stay untouched. *)
  Definition error_source (R : iProp Σ) p cls (is_instance : bool) : iProp Σ :=
    (header_bit R p 30 is_instance ∗
      if is_instance then □ (R -∗ object_type p cls ∗ (object_type p cls -∗ R))
      else ⌜p = cls⌝)%I.

  Lemma wps_normalize_error env f frame p cls q is_instance R Φ :
    given_layout frame -> given_checks env -∗ error_source R p cls is_instance -∗
    given_args frame p q -∗ R -∗
    (given_args frame cls q -∗ R -∗
      WPs Goto "#3" {{ given_blocks env f frame, Φ }}) -∗
    WPs Goto "#16" {{ given_blocks env f frame, Φ }}.
  Proof.
    iIntros ([Ha Hb]) "#Hchecks [#Hinstance Htype] [Ha Hb] HR Hnext".
    given_jump. given_jump. wps_bind.
    iPoseProof (read_header_bit env R _ p 30 is_instance ltac:(done) ltac:(done) ltac:(done) Ha
      with "Hchecks Hinstance") as "#Hread".
    iApply ("Hread" with "[$Ha $HR]"). iIntros (v Hv) "[Ha HR]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct is_instance.
    - given_jump. wps_bind.
      iDestruct ("Htype" with "HR") as "[Hobj Hclose]".
      iDestruct "Hchecks" as "[#Hget _]".
      iPoseProof (read_receiver_type _ _ p cls Ha with "Hget") as "#Hreceiver".
      iPoseProof (read_cast with "Hreceiver") as "#Hcast".
      iApply ("Hcast" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
      iIntros (_) "Ha". by iApply ("Hnext" with "[$Ha $Hb] (Hclose Hobj)").
    - given_jump. iDestruct "Htype" as %->.
      by iApply ("Hnext" with "[$Ha $Hb] HR").
  Qed.

  Lemma wps_given_leaf env f frame p cls q is_instance result R (Φ : val -> iProp Σ) :
    given_layout frame -> given_checks env -∗ error_source R p cls is_instance -∗
    exception_class R cls -∗ exception_class R q -∗
    reads_flag R (call_pair (given_subtype env) cls q) result -∗
    given_args frame p q -∗ given_locals frame -∗ R -∗
    (∀ v, ⌜val_to_Z v i32 = Some (bool_to_Z result)⌝ -∗ R -∗ Φ v) -∗
    WPs Goto "#16" {{ given_blocks env f frame, given_post frame Φ }}.
  Proof.
    iIntros (Hlayout) "#Hchecks Hsource #Hclass #Htarget #Hsub Hargs Hlocals HR HΦ".
    iApply (wps_normalize_error _ _ _ _ _ _ _ _ _ Hlayout with "Hchecks Hsource Hargs HR").
    iIntros "Hargs HR". given_jump. wps_bind.
    destruct Hlayout as [Ha Hb].
    iPoseProof (read_exception_pair _ _ _ _ _ _ Ha Hb with "Hchecks Hclass Htarget") as "#Hpair".
    iApply ("Hpair" with "[$Hargs $HR]"). iIntros (v Hv) "[[Ha Hb] HR]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). given_jump. wps_bind.
    iPoseProof (read_local _ cls Ha) as "#Hleft".
    iPoseProof (read_local _ q Hb) as "#Hright".
    iPoseProof (read_cast with "Hleft") as "#Hfirst".
    iPoseProof (read_cast with "Hright") as "#Hsecond".
    iPoseProof (flag_call_pair with "Hfirst Hsecond Hsub") as "#Hcall".
    iApply ("Hcall" with "[$Ha $Hb $HR]"). iIntros (r Hr) "[[Ha Hb] HR]".
    iApply wps_return. iApply (given_done _ _ _ _ _ (conj Ha Hb) with "[$Ha $Hb] Hlocals").
    by iApply ("HΦ" with "[] HR").
  Qed.

  Global Instance persistent_error_source R p cls is_instance :
    Persistent (error_source R p cls is_instance).
  Proof. destruct is_instance; rewrite /error_source; apply _. Qed.

  (* A single class target never reads tuple storage or recursively
     invokes the matcher, regardless of the source being an instance. *)
  Lemma read_given_one env f p cls q is_instance result R :
    fntbl_entry f (given_body env f) -∗ given_checks env -∗
    error_source R p cls is_instance -∗ exception_class R cls -∗
    header_bit R q 26 false -∗ exception_class R q -∗
    reads_flag R (call_pair (given_subtype env) cls q) result -∗
    reads_flag R (call_pair f p q) result.
  Proof.
    iIntros "#Hfn #Hchecks #Hsource #Hclass #Htuple #Htarget #Hsub !>" (Φ) "HR HΦ".
    iPoseProof "Hsource" as "[#Hbit _]". iDestruct (header_bounds with "Hbit HR") as "#Hp".
    iApply (wp_given_enter with "Hfn Hchecks Hp Htuple HR").
    iNext. iIntros (frame Hlayout) "Hargs Hlocals HR".
    by iApply (wps_given_leaf _ _ _ _ _ _ _ _ _ _ Hlayout
      with "Hchecks Hsource Hclass Htarget Hsub Hargs Hlocals HR HΦ").
  Qed.
End ClassTarget.
