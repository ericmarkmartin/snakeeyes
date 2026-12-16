From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells ObjectDropType TruthOps Probe
  SequenceCheck FeatureSizes TypeName BytesViewCode BytesViewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bytes_flag flags := feature flags (1 ≪ 27).
Definition bytes_name_call e a :=
  type_name_call (bv_format e) (bv_type_exc e) (bv_fmt e) struct__typeobject (drop_type (bv_type e) a).

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_bytes_guard e a p t flags P join yes no blocks Φ :
    fntbl_entry (bv_feature e) impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (bv_type e) p) t -∗
    pointer_word a p -∗ P -∗ type_flags t flags -∗
    (pointer_word a p -∗ P -∗ type_flags t flags -∗
      WPs (if bytes_flag flags then no else yes) {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}: lacks_feature (bv_feature e) (bv_type e) 27 a
      then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hfeature #Hget Ha HP Hflags Hnext".
    iPoseProof (read_drop_type _ a with "Hget") as "#Htype".
    iPoseProof (read_feature_bit _ _ _ t flags 27 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Htype") as "#Hread".
    iPoseProof (flag_negate with "Hread") as "#Hguard". wps_bind.
    iApply ("Hguard" with "[$Ha $HP $Hflags]"). iIntros (v Hv) "[[Ha HP] Hflags]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    rewrite /bytes_flag. destruct (feature flags (1 ≪ 27));
      by iApply ("Hnext" with "Ha HP Hflags").
  Qed.

  (* The failed family test reads Py_TYPE again to obtain tp_name.
     Restore the fields before entering the fixed-arity format adapter. *)
  Definition bytes_named_error e t P Q :=
    (∃ exc name q, ⌜has_layout_loc (bv_type_exc e) void*⌝ ∗
      bv_type_exc e ↦{q} val_of_loc exc ∗ ptr_field t struct__typeobject "tp_name" name ∗
      (P -∗ bv_type_exc e ↦{q} val_of_loc exc -∗ ptr_field t struct__typeobject "tp_name" name -∗
        WP Call (Val (bv_format e)) [Val exc; Val (bv_fmt e); Val name] {{ _, Q }}))%I.

  Lemma wp_bytes_named_error e a p t P Q :
    reads_ptr P (call_ptr (bv_type e) p) t -∗ pointer_word a p -∗ P -∗
    bytes_named_error e t P Q -∗
    WP bytes_name_call e a {{ _, pointer_word a p ∗ Q }}.
  Proof.
    iIntros "#Hget Ha HP (%exc & %name & %q & %Hcell & Hcell & Hname & Hreport)".
    iPoseProof (read_drop_type _ a with "Hget") as "#Htype".
    iApply (wp_type_name_call _ _ _ struct__typeobject _ _ _ _ _ _ _
      ltac:(by eexists) Hcell with "Htype [$Ha $HP] Hcell Hname").
    iIntros "[Ha HP] Hcell Hname".
    iApply (wp_wand with "(Hreport HP Hcell Hname)"). iIntros (r) "HQ". by iFrame.
  Qed.
End Check.
