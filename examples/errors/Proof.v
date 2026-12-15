From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Unary Binary Nullary Forward Status Reference Exception Stack Errors.
From SnakeEyes.Examples.Errors Require Import Code.

Definition builtin_client kind :=
  match kind with BadArgument => impl_client_bad_argument | NoMemory => impl_client_no_memory
                | BadInternalCall => impl_client_bad_internal end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Let view := exceptions model.

  Lemma wp_set_none client api :
    fntbl_entry client (impl_client_set_none api) -∗ set_none_spec model runtime receiver api -∗
    set_none_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w Hcls) "Hp Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_set_object client api :
    fntbl_entry client (impl_client_set_object api) -∗ set_object_spec model runtime receiver api -∗
    set_object_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q cls value w Hcls) "Hp Hq Hw".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc p; val_of_loc q] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_set_string client api :
    fntbl_entry client (impl_client_set_string api) -∗ set_string_spec model runtime receiver api -∗
    set_string_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q cls bytes w Hcls) "Hp Hq Hw".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc p; val_of_loc q] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_builtin kind client api :
    fntbl_entry client (builtin_client kind api) -∗ builtin_spec model runtime kind api -∗
    builtin_spec model runtime kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw".
    destruct kind; try (iApply (wp_forward_nullary with "Hfn"); iApply ("Hapi" with "Hw")).
    rewrite /builtin_return. iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_matches client api :
    fntbl_entry client (impl_client_matches api) -∗ matches_spec runtime receiver view api -∗
    matches_spec runtime receiver view client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p target classes w e Htargets) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_given_matches client api :
    fntbl_entry client (impl_client_given_matches api) -∗ given_matches_spec runtime receiver view api -∗
    given_matches_spec runtime receiver view client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q obj cls target classes w err Hcls Htargets) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] [] Hp Hq Hw"); done.
  Qed.

  Definition probe_post := set_matches_post model runtime receiver.

  (* The constructor can raise a different exception. Re-establish the
     target in the resulting world before consulting the new indicator. *)
  Lemma wp_set_matches client check set p q cls target w :
    class_valid view w cls ->
    (forall e after, set_object model cls None w e after -> exists classes, targets view after target classes) ->
    fntbl_entry client (impl_client_set_matches check set) -∗
    set_none_spec model runtime receiver set -∗ matches_spec runtime receiver view check -∗
    receiver p cls -∗ receiver q target -∗ runtime w None -∗
    WP call_pair client p q {{ probe_post p q cls target w }}.
  Proof.
    iIntros (Hcls Htargets) "Hfn Hset Hcheck Hp Hq Hw".
    iPoseProof (wp_set_matches_calls model runtime receiver set check p q cls target w
      Hcls Htargets with "Hset Hcheck Hp Hq Hw") as "Hcalls".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcalls"). iIntros (ignored) "Hcheck".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcheck"). iIntros (v) "Hpost". iApply wps_return.
    iFrame "Hpost". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Corollary wp_match_member client api p target classes w e :
    targets view w target classes ->
    class_valid view w (class_of view w e) -> In (class_of view w e) classes ->
    fntbl_entry client (impl_client_matches api) -∗ matches_spec runtime receiver view api -∗
    receiver p target -∗ runtime w (Some e) -∗
    WP call_ptr client p {{ v, receiver p target ∗ ⌜val_to_Z v i32 = Some 1⌝ ∗ runtime w (Some e) }}.
  Proof.
    iIntros (Ht Hv Hin) "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_matches_member runtime receiver view api p target classes w e
      with "Hapi Hp Hw").
  Qed.

  Variable owned : loc -> E -> iProp Σ.

  Lemma wp_capture_object client set take p q cls x w :
    class_valid view w cls ->
    fntbl_entry client (impl_client_capture_object take set) -∗
    set_object_spec model runtime receiver set -∗ get_raised_spec runtime owned take -∗
    receiver p cls -∗ live_argument receiver q x -∗ runtime w None -∗
    WP call_pair client p q {{ captured_object model runtime receiver owned p q cls x w }}.
  Proof.
    iIntros (Hcls) "Hfn Hset Htake Hp Hq Hw".
    iPoseProof (wp_capture_object_calls model runtime receiver owned set take p q cls x w
      Hcls with "Hset Htake Hp Hq Hw") as "Hcalls".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hcalls"). iIntros (ignored) "Htake".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Htake"). iIntros (v) "Hpost". iApply wps_return.
    iFrame "Hpost". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
