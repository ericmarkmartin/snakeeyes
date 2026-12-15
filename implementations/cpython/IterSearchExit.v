From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects IteratorDispatch Search IterSearch.
From SnakeEyes.CAPI Require Import Binary Unary Stack CString.
From SnakeEyes.CPython Require Import ReferenceTemps BufferRequest HashFailure
  IterSearchFrame IterSearchCounter IterSearchAdvance IterSearchCalls IterSearchNext.

Local Open Scope string_scope.

Definition scan_exception env why :=
  match why with Absent => sc_value_error env | SearchOverflow => sc_overflow env end.

Definition scan_message env op why :=
  match why with
  | Absent => sc_missing_message env
  | SearchOverflow => match op with Count => sc_count_message env | _ => sc_index_message env end
  end.

Definition scan_message_text op why :=
  match why with
  | Absent => "sequence.index(x): x not in sequence"
  | SearchOverflow => match op with
      | Count => "count exceeds C integer size"
      | _ => "index exceeds C integer size"
      end
  end.

Definition scan_diagnostic env op why :=
  Call (Val (sc_set_string env)) [(use{PtrOp} (Val (scan_exception env why)))%E;
    AddrOf (Val (scan_message env op why)) ].

Section Exit.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable protocol : search_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cursor : loc -> O -> iProp Σ.
  Variable env : scan_symbols.
  Local Notation release := (release_iterator (search_iterators protocol)).

  Definition scan_reports : iProp Σ :=
    (□ ∀ op why w, runtime w None -∗
      ∃ q exc, ⌜has_layout_loc (scan_exception env why) void*⌝ ∗
        scan_exception env why ↦{q} val_of_loc exc ∗
        cstring (scan_message env op why) (abstract_bytes (scan_message_text op why)) ∗
        (scan_exception env why ↦{q} val_of_loc exc -∗
          cstring (scan_message env op why) (abstract_bytes (scan_message_text op why)) -∗
          WP call_pair (sc_set_string env) exc (scan_message env op why)
            {{ _, ∃ e after, ⌜scan_error protocol why w e after⌝ ∗ runtime after (Some e) }}))%I.

  Lemma wps_scan_diagnostic mode f op why w Φ :
    scan_reports -∗ runtime w None -∗
    (∀ e after, ⌜scan_error protocol why w e after⌝ -∗ runtime after (Some e) -∗
      WPs Goto "Fail" {{scan_blocks env mode f, Φ}}) -∗
    WPs Goto (scan_reject op why) {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros "#Hreport Hw Hnext".
    iDestruct ("Hreport" $! op why w with "Hw") as (q exc Hcell) "(Hcell & Hmsg & Hcall)".
    iApply (wps_goto _ _ _ (expr: scan_diagnostic env op why; Goto "Fail")%E);
      first by destruct mode, op, why.
    iNext. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply (wp_wand with "(Hcall Hcell Hmsg)"). iIntros (v) "Hafter".
    iDestruct "Hafter" as (e after He) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    by iApply ("Hnext" with "[] Hw").
  Qed.

  Definition scan_exit f i q : iProp Σ :=
    (sc_seq f ↦|void*| ∗ scan_running f i q ∗ closed_counter f)%I.

  Lemma wps_scan_done mode f i it q w err v n Φ :
    scan_layout f -> val_to_Z v i64 = Some n ->
    scan_drop_it protocol runtime cursor env -∗
    cursor i it -∗ runtime w err -∗ scan_exit f i q -∗ sc_n f ↦ v -∗
    (∀ after, ⌜release it err w after⌝ -∗ runtime after err -∗ scan_stack f -∗ Φ v) -∗
    WPs Goto "Done" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros ((_ & Hb & _ & _ & _ & Hit & Hn & _) Hv)
      "#Hdrop Hi Hw (Hseq & (Hit & Ha & Hb & Hc) & Ho & Hwrap) Hn Hnext".
    scan_jump mode. iApply (wps_release_local _ _ _ _ _ _ _ Hit with "Hit (Hdrop Hi Hw)").
    iIntros "Hit Hafter". iDestruct "Hafter" as (after Hrelease) "Hw".
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply wps_return. iApply ("Hnext" with "[] Hw"); first done.
    iPoseProof (forget_int _ _ _ _ Hn Hv with "Hn") as "Hn".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    by iFrame.
  Qed.

  Lemma wps_scan_fail mode f i it q w e Φ :
    scan_layout f ->
    scan_drop_it protocol runtime cursor env -∗
    cursor i it -∗ runtime w (Some e) -∗ scan_exit f i q -∗ sc_n f ↦|it_layout i64| -∗
    (∀ after, ⌜release it (Some e) w after⌝ -∗ runtime after (Some e) -∗
       scan_stack f -∗ Φ (i2v (-1) i64)) -∗
    WPs Goto "Fail" {{scan_blocks env mode f, Φ}}.
  Proof.
    iIntros (Hl) "#Hdrop Hi Hw Hexit Hn Hnext".
    scan_jump mode. wps_bind. iApply wp_hash_sentinel.
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first done. iIntros (_) "Hn".
    by iApply (wps_scan_done _ _ _ _ _ _ _ _ (-1) _ Hl
      with "Hdrop Hi Hw Hexit Hn Hnext").
  Qed.
End Exit.
