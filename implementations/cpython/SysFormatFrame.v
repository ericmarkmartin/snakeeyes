From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Stack BuildInput.
From SnakeEyes.CPython Require Import ReferenceWrappers SysFormatBinding.
Local Open Scope string_scope.

Record stream_frame := StreamFrame {
  sf_key : loc;
  sf_output : loc;
  sf_format : loc;
  sf_cursor : loc;
  sf_file : loc;
  sf_utf8 : loc;
  sf_thread : loc;
  sf_message : loc;
  sf_saved : loc
}.

Definition stream_blocks e f :=
  subst_stmt [("key", val_of_loc (sf_key f)); ("fp", val_of_loc (sf_output f));
    ("format", val_of_loc (sf_format f)); ("va", val_of_loc (sf_cursor f));
    ("file", val_of_loc (sf_file f)); ("utf8", val_of_loc (sf_utf8 f));
    ("tstate", val_of_loc (sf_thread f)); ("message", val_of_loc (sf_message f));
    ("exc", val_of_loc (sf_saved f))] <$> f_code (stream_body e).

Ltac stream_jump :=
  iApply wps_goto; [reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition slot (a p : loc) := (⌜has_layout_loc a void*⌝ ∗ a ↦ val_of_loc p)%I.
  Definition local_ref (a p : loc) v :=
    (⌜has_layout_loc a void* ∧ val_to_loc v = Some p⌝ ∗ a ↦ v)%I.

  Definition initial f key fp (fmt : format_arg) va :=
    (slot (sf_key f) key ∗ slot (sf_output f) fp ∗
     slot (sf_format f) fmt.1 ∗ slot (sf_cursor f) va ∗
     sf_file f ↦|void*| ∗ sf_utf8 f ↦|void*| ∗ sf_thread f ↦|void*| ∗
     sf_message f ↦|void*| ∗ sf_saved f ↦|void*|)%I.

  Definition cleared f :=
    (sf_key f ↦|void*| ∗ sf_output f ↦|void*| ∗ sf_file f ↦|void*| ∗
     sf_utf8 f ↦|void*| ∗ sf_message f ↦|void*|)%I.

  Definition returned f (Φ : val -> iProp Σ) v :=
    (cleared f ∗ sf_format f ↦|void*| ∗ sf_cursor f ↦|void*| ∗
     sf_thread f ↦|void*| ∗ sf_saved f ↦|void*| ∗ Φ v)%I.

  Lemma wp_stream_frame e fn key fp fmt va Φ :
    fntbl_entry fn (stream_body e) -∗
    (∀ f, initial f key fp fmt va -∗
      WPs Goto "#0" {{ stream_blocks e f, returned f Φ }}) -∗
    WP sys_format fn key fp (fmt,va) {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc fn)
      [val_of_loc key; val_of_loc fp; val_of_loc fmt.1; val_of_loc va] with "Hfn").
    - apply val_to_of_loc.
    - do 4 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? more ? Hb Hmore]; subst.
      inversion Hmore as [|c ? rest ? Hc Hrest]; subst.
      inversion Hrest as [|d ? remaining ? Hd Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|file [|buf [|t [|msg [|exc [|? ?]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
      iDestruct "Hlocals" as "(Hfile & Hbuf & Ht & Hmsg & Hexc & _)".
      set f := StreamFrame a b c d file buf t msg exc.
      iExists (returned f Φ). iSplitL.
      + iApply ("Hbody" $! f). rewrite /initial /slot /f /=. by iFrame.
      + iIntros (v) "((Ha & Hb & Hfile & Hbuf & Hmsg) & Hc & Hd & Ht & Hexc & HΦ)".
        rewrite /f /=. by iFrame.
  Qed.

  (* Preserve the original representation when a saved null exception
     is passed back to _PyErr_SetRaisedException. *)
  Lemma wps_restore e f t p v Φ :
    slot (sf_thread f) t -∗ local_ref (sf_saved f) p v -∗ cleared f -∗
    sf_format f ↦|void*| -∗ sf_cursor f ↦|void*| -∗
    run (put e t) v (λ _, Φ VOID) -∗
    WPs Goto "#1" {{ stream_blocks e f, returned f Φ }}.
  Proof.
    iIntros "[%Ht Ht] [%He He] Hdead Hfmt Hva Hput". destruct He as [He Hv].
    stream_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
    iApply (wp_reference_load _ _ _ _ He Hv with "He"). iIntros "He".
    iApply (wp_wand with "Hput"). iIntros (u) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    iPoseProof (forget_reference _ _ _ He Hv with "He") as "He".
    by iFrame.
  Qed.
End Frame.
