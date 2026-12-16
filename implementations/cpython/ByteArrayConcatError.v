From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack CString.
From SnakeEyes.CPython Require Import Fields SizeDispatch ReserveCells UCS4Widen ObjectDropType
  BufferRequest ByteArrayConcatCode ByteArrayConcatFrame ByteArrayConcatRelease
  ByteArrayConcatDone.

Local Open Scope string_scope.

Definition ac_text := abstract_bytes "can't concat %.100s to %.100s".
Definition ac_name e a :=
  (use{PtrOp} ((LValue (drop_type (ac_type e) a)) at{struct__typeobject} "tp_name"))%E.
Definition ac_report_call e s :=
  Call (Val (ac_report e)) [(use{PtrOp} (Val (ac_error e)))%E; Val (ac_message e);
    ac_name e (ac_b s); ac_name e (ac_a s)].

Definition ac_type_name e arg :=
  (use{PtrOp} ((LValue (Call (Val (ac_type e)) [UnOp (CastOp PtrOp) PtrOp arg]))
    at{struct__typeobject} "tp_name"))%E.

Definition ac_report_from e arg b :=
  Call (Val (ac_report e)) [(use{PtrOp} (Val (ac_error e)))%E; Val (ac_message e);
    ac_name e b; ac_type_name e arg].

Section Diagnostic.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition ac_named p t name :=
    (object_type p t ∗ ptr_field t struct__typeobject "tp_name" name)%I.

  Lemma read_ac_name_from e arg (P : iProp Σ) p t name :
    fntbl_entry (ac_type e) impl_Py_TYPE -∗ reads_ptr P arg p -∗
    reads_ptr (P ∗ ac_named p t name) (ac_type_name e arg) name.
  Proof.
    iIntros "#Htype #Harg !>" (Φ) "(Ha & Hobj & Hfield) Hnext".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hget".
    iAssert (reads_ptr (P ∗ object_type p t)
      (Call (Val (ac_type e)) [UnOp (CastOp PtrOp) PtrOp arg]) t)%I as "#Hclass".
    { iIntros "!>" (Ψ) "[Ha Hp] HΨ". iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_cast with "Harg") as "#Hcast".
      iApply ("Hcast" with "Ha"). iIntros "Ha".
      iApply ("Hget" with "Hp"). iIntros "Hp". by iApply ("HΨ" with "[$Ha $Hp]"). }
    iPoseProof (read_field _ _ _ struct__typeobject "tp_name" name ltac:(by eexists)
      with "Hclass") as "#Hread".
    iApply ("Hread" with "[Ha Hobj Hfield]"); first by iFrame.
    iIntros "[[Ha Hobj] Hfield]". by iApply ("Hnext" with "[$Ha $Hobj $Hfield]").
  Qed.

  Lemma read_ac_name e a p t name :
    fntbl_entry (ac_type e) impl_Py_TYPE -∗
    reads_ptr (pointer_word a p ∗ ac_named p t name) (ac_name e a) name.
  Proof.
    iIntros "Htype". iApply (read_ac_name_from with "Htype []"). iApply read_cursor.
  Qed.

  Definition ac_error_fields e p q exc t u left right :=
    (⌜has_layout_loc (ac_error e) void*⌝ ∗
      (∃ fraction, ac_error e ↦{fraction} val_of_loc exc) ∗
      ac_named p t left ∗ ac_named q u right ∗
      ∃ fmt l r xs ys, cstring_fraction (ac_message e) fmt ac_text ∗
        cstring_fraction left l xs ∗ cstring_fraction right r ys)%I.

  (* The pinned varargs call is exposed through a checked four-pointer
     adapter. Its spec must handle the original exporter exception. *)
  Definition ac_diagnostic e p q Q :=
    (fntbl_entry (ac_type e) impl_Py_TYPE ∗
     ∃ exc t u left right,
       let fields := ac_error_fields e p q exc t u left right in
       fields ∗ (fields -∗
         WP Call (Val (ac_report e)) [Val exc; Val (ac_message e); Val right; Val left]
           {{ _, Q }}))%I.

  (* A caller-owned source slot can be handed back at the diagnostic
     call. This permits a reentrant error formatter to mutate the slot. *)
  Definition ac_diagnostic_with e p q (P : iProp Σ) Q :=
    (fntbl_entry (ac_type e) impl_Py_TYPE ∗
     ∃ exc t u left right,
       let fields := ac_error_fields e p q exc t u left right in
       fields ∗ (P -∗ fields -∗
         WP Call (Val (ac_report e)) [Val exc; Val (ac_message e); Val right; Val left]
           {{ _, Q }}))%I.

  Lemma wp_ac_report_from e arg b p q (P : iProp Σ) Q :
    reads_ptr P arg p -∗ P -∗ pointer_word b q -∗ ac_diagnostic_with e p q P Q -∗
    WP ac_report_from e arg b {{ _, pointer_word b q ∗ Q }}.
  Proof.
    iIntros "#Hread Ha Hb [#Htype Hdiagnostic]".
    iDestruct "Hdiagnostic" as (exc t u left right) "[Hfields Hcall]".
    iDestruct "Hfields" as "(%Hlayout & (%frac & Hcell) & Hx & Hy & Hstrings)".
    iPoseProof (read_ac_name_from e arg _ p t left with "Htype Hread") as "#Hleft".
    iPoseProof (read_ac_name e b q u right with "Htype") as "#Hright".
    rewrite /ac_report_from. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc. iApply @wp_value.
    iApply ("Hright" with "[$Hb $Hy]"). iIntros "[Hb Hy]".
    iApply ("Hleft" with "[$Ha $Hx]"). iIntros "[Ha Hx]".
    iApply (wp_wand with "(Hcall Ha [Hcell Hx Hy Hstrings])"); first by iFrame.
    iIntros (v) "HQ". by iFrame.
  Qed.

  Lemma wp_ac_report e s p q Q :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗ ac_diagnostic e p q Q -∗
    WP ac_report_call e s {{ _, pointer_word (ac_a s) p ∗ pointer_word (ac_b s) q ∗ Q }}.
  Proof.
    iIntros "Ha Hb [Htype Hdiagnostic]".
    iPoseProof (wp_ac_report_from e (use{PtrOp} (Val (ac_a s)))%E _ _ _ _ (pointer_word (ac_a s) p ∗ Q)%I
      with "[] Ha Hb [Htype Hdiagnostic]") as "Hcall"; first iApply read_cursor.
    { iFrame "Htype". iDestruct "Hdiagnostic" as (exc t u left right) "[Hfields Hcall]".
      iExists exc, t, u, left, right. iFrame "Hfields". iIntros "Ha Hfields".
      iApply (wp_wand with "(Hcall Hfields)"). iIntros (v) "HQ". by iFrame. }
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hb [Ha HQ]]". by iFrame.
  Qed.

  Lemma wps_ac_error e s p q (Φ : val -> iProp Σ) :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗
    ac_diagnostic e p q (ac_done e s (Φ (val_of_loc NULL_loc))) -∗
    WPs Goto "#14" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd Herror".
    iPoseProof (wp_ac_report with "Ha Hb Herror") as "Hcall".
    ac_jump. wps_bind. iApply (wp_wand with "Hcall"). iIntros (v) "(Ha & Hb & Hdone)".
    iPoseProof (ac_initial with "Ha Hb Hd") as "Hlocals".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply (wps_ac_done with "Hlocals Hdone").
  Qed.
End Diagnostic.
