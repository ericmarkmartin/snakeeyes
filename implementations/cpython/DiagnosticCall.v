From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ternary Stack.
From SnakeEyes.CPython Require Import Fields Thread DiagnosticCode.

Local Open Scope string_scope.

Definition diagnostic_format (fn t system format file : loc) (line : val) :=
  Call (Val fn) [Val t; Val system; Val format; Val file; Val line].

Definition internal_error (fn file : loc) (line : val) := Call (Val fn) [Val file; Val line].

Section Calls.
  Context `{!refinedcG Σ}.

  Definition error_symbol (cell h : loc) :=
    (⌜has_layout_loc cell void*⌝ ∗ ∃ q, cell ↦{q} val_of_loc h)%I.

  Lemma read_error_symbol cell h :
    ⊢ reads_ptr (error_symbol cell h) (use{PtrOp} (Val cell))%E h.
  Proof.
    iIntros "!>" (Φ) "[%Hcell Hh] HΦ". iDestruct "Hh" as (q) "Hh".
    iApply (wp_deref with "Hh"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hh". rewrite mem_cast_id_loc.
    iApply "HΦ". iSplit; first done. by iExists q.
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.

  (* This entry is used by CPython's internal bad-call macro. The
     external formatting adapter has one concrete argument shape. *)
  Theorem wp__PyErr_BadInternalCall api get t cell system format fn file line l w err (P : iProp Σ) :
    val_to_Z line i32 = Some l ->
    fntbl_entry api (impl__PyErr_BadInternalCall cell format get fn) -∗
    thread_get runtime get t -∗ runtime w err -∗
    (runtime w err -∗ error_symbol cell system ∗
      (error_symbol cell system -∗ WP diagnostic_format fn t system format file line {{ _, P }})) -∗
    WP internal_error api file line {{ _, P }}.
  Proof.
    iIntros (Hline) "Hapi #Hget Hw Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc file; line] with "Hapi").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hline)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|m [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hm _]".
      iExists (λ _, (a ↦|void*| ∗ b ↦|it_layout i32| ∗ m ↦|void*| ∗ P)%I).
      iSplitL; last by iIntros (v) "(Ha & Hb & Hm & HP)"; iFrame.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply (wps_get_thread with "Hget Hw Hm"). iIntros (Hm) "Hm Hw".
      iDestruct ("Hnext" with "Hw") as "[Hsymbol Hcall]".
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iPoseProof (read_error_symbol cell system) as "#Hread".
      iApply ("Hread" with "Hsymbol"). iIntros "Hsymbol".
      rewrite /AddrOf. iApply @wp_value.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_int_local _ _ _ _ _ Hb Hline with "Hb"). iIntros "Hb".
      iApply (wp_wand with "(Hcall Hsymbol)"). iIntros (r) "HP".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hline with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame.
  Qed.

  (* Both public fixed diagnostics load a thread, a global exception
     class and a literal. The generated return operand distinguishes
     a void bad-internal call from a zero-valued bad-argument call. *)
  Lemma wp_thread_literal body api (get t cell h message fn : loc) (result : val) w err
      (Φ : val -> iProp Σ) :
    f_args body = [] -> f_local_vars body = [("tstate", void*)] -> f_init body = "#0" ->
    f_code body !! "#0" = Some (
      "tstate" <-{PtrOp} Call (Val get) [];
      expr: (Call (Val fn) [@{expr} use{PtrOp} ("tstate"); use{PtrOp} (Val cell);
        &(Val message)]);
      Return (Val result))%E ->
    fntbl_entry api body -∗ thread_get runtime get t -∗ runtime w err -∗
    (runtime w err -∗ error_symbol cell h ∗
      (error_symbol cell h -∗ WP call_three fn t (val_of_loc h) message {{ _, Φ result }})) -∗
    WP Call (Val api) [] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocal Hinit Hcode) "Hapi #Hget Hw Hnext".
    iApply (wp_thread_frame with "Hapi"); [done|done|done|].
    iIntros (m) "Hm". iApply wps_goto; first by rewrite /thread_blocks lookup_fmap Hcode.
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Hm"). iIntros (Hm) "Hm Hw".
    iDestruct ("Hnext" with "Hw") as "[Hsymbol Hcall]".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
    iPoseProof (read_error_symbol cell h) as "#Hread".
    iApply ("Hread" with "Hsymbol"). iIntros "Hsymbol".
    rewrite /AddrOf. iApply @wp_value.
    iApply (wp_wand with "(Hcall Hsymbol)"). iIntros (r) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Hm with "Hm") as "Hm". by iFrame.
  Qed.

  (* The public function takes no arguments and selects the fixed
     SystemError message without consuming a formatting cursor. *)
  Lemma wp_bad_internal_thread api get t cell system message fn w err (P : iProp Σ) :
    fntbl_entry api (impl_PyErr_BadInternalCall cell message fn get) -∗
    thread_get runtime get t -∗ runtime w err -∗
    (runtime w err -∗ error_symbol cell system ∗
      (error_symbol cell system -∗ WP call_three fn t (val_of_loc system) message {{ _, P }})) -∗
    WP Call (Val api) [] {{ _, P }}.
  Proof.
    iIntros "Hapi Hget Hw Hnext".
    iApply (wp_thread_literal _ _ get t cell system message fn VOID
      with "Hapi Hget Hw Hnext"); done.
  Qed.
End Calls.
