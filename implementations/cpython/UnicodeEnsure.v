From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells Probe TypeName ObjectDropType
  ReferenceWrappers UnicodeAppendCode UnicodeJoinFrame UnicodeJoinGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uc_type_message e fmt a :=
  type_name_call (uc_report e) (uc_error e) fmt struct__typeobject
    (drop_type (uj_type (uc_common e)) a).

Section Ensure.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ) (Φ : val -> iProp Σ).

  (* The two errors have distinct literals. The formatter receives the
     actual exception pointer and the freshly read name of the type. *)
  Definition uc_report_type e (fmt : loc) p Q :=
    (∃ t name exc fraction S, reads_ptr S (call_ptr (uj_type (uc_common e)) p) t ∗ S ∗
      ⌜has_layout_loc (uc_error e) void*⌝ ∗ uc_error e ↦{fraction} val_of_loc exc ∗
      ptr_field t struct__typeobject "tp_name" name ∗
      (S -∗ uc_error e ↦{fraction} val_of_loc exc -∗ ptr_field t struct__typeobject "tp_name" name -∗
        WP Call (Val (uc_report e)) [Val exc; Val fmt; Val name] {{ _, Q }}))%I.

  Lemma wp_uc_report e fmt a p Q :
    pointer_word a p -∗ uc_report_type e fmt p Q -∗
    WP uc_type_message e fmt a {{ _, pointer_word a p ∗ Q }}.
  Proof.
    iIntros "Ha (%t & %name & %exc & %q & %S & #Hget & HS & %Hcell & Hcell & Hname & Hreport)".
    iPoseProof (read_drop_type _ a with "Hget") as "#Htype".
    iApply (wp_type_name_call _ _ _ struct__typeobject _ _ _ _ _ _ _
      ltac:(by eexists) Hcell with "Htype [$Ha $HS] Hcell Hname").
    iIntros "[Ha HS] Hcell Hname".
    iApply (wp_wand with "(Hreport HS Hcell Hname)"). iIntros (r) "HQ". by iFrame.
  Qed.

  Theorem wp_ensure_unicode e p P (ok : bool) Φ :
    fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    uj_check (uc_common e) p P ok -∗ P -∗
    (P -∗ if ok then Φ (i2v 0 i32)
          else uc_report_type e (uc_left_format e) p (Φ (i2v (-1) i32))) -∗
    WP call_ptr (uc_ensure e) p {{ Φ }}.
  Proof.
    iIntros "Hfn #Hcheck HP Hnext".
    iApply (wp_reference_frame _ _ "obj" _ p with "Hfn"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha". uj_jump. wps_bind.
    iApply ("Hcheck" $! a with "[$Ha $HP]"); first done.
    iIntros (v Hv) "[Ha HP]". iSpecialize ("Hnext" with "HP"). iApply wps_if; first exact Hv.
    destruct ok.
    - uj_jump. uj_jump. iApply wps_return. iFrame "Hnext". by iApply forget_word.
    - uj_jump. wps_bind.
      iPoseProof (wp_uc_report with "Ha Hnext") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v') "[Ha Hresult]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. iFrame "Hresult". by iApply forget_word.
  Qed.
End Ensure.
