From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ternary Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe HashSlotCode
  ReferenceTemps MethodLookupFrame.

Local Open Scope string_scope.

Definition getter_expr env f :=
  Call (use{PtrOp} (Val (ml_getter f)))%E
    [(use{PtrOp} (Val (ml_result f)))%E; (use{PtrOp} (Val (ml_self f)))%E;
      UnOp (CastOp PtrOp) PtrOp (receiver_type (ml_type env) (ml_self f))].

Section Getter.
  Context `{!refinedcG Σ}.

  Lemma wp_getter_expr env f p owner r g (Φ : val -> iProp Σ) :
    has_layout_loc (ml_self f) void* -> has_layout_loc (ml_result f) void* ->
    has_layout_loc (ml_getter f) void* ->
    fntbl_entry (ml_type env) impl_Py_TYPE -∗
    ml_self f ↦ val_of_loc p -∗ ml_result f ↦ val_of_loc r -∗
    ml_getter f ↦ val_of_loc (fn_loc g) -∗ object_type p owner -∗
    (ml_self f ↦|void*| -∗ ml_result f ↦ val_of_loc r -∗ ml_getter f ↦|void*| -∗
      object_type p owner -∗ WP call_three (fn_loc g) r (val_of_loc p) owner {{ Φ }}) -∗
    WP getter_expr env f {{ Φ }}.
  Proof.
    iIntros (Ha Hr Hg) "#Htype Ha Hr Hg Howner Hnext". iApply wp_call_bind.
    iApply (wp_ptr_local _ _ _ Hg with "Hg"). iIntros "Hg".
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_receiver_type _ _ p owner Ha with "Htype") as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply ("Hcast" with "[$Ha $Howner]"). iIntros "[Ha Howner]".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hg with "Hg") as "Hg".
    by iApply ("Hnext" with "Ha Hr Hg Howner").
  Qed.

  (* Py_SETREF calls the descriptor with (descriptor, self, type(self)),
     stores the new reference (possibly NULL), then releases the old
     reference. Both calls can have effects. *)
  Theorem wps_lookup_getter env f p owner r g (Φ : val -> iProp Σ) :
    has_layout_loc (ml_self f) void* -> has_layout_loc (ml_result f) void* ->
    has_layout_loc (ml_getter f) void* ->
    fntbl_entry (ml_type env) impl_Py_TYPE -∗ object_type p owner -∗
    ml_self f ↦ val_of_loc p -∗ ml_name f ↦|void*| -∗ ml_unbound f ↦|void*| -∗
    ml_result f ↦ val_of_loc r -∗ ml_getter f ↦ val_of_loc (fn_loc g) -∗
    ml_old f ↦|void*| -∗ ml_dst f ↦|void*| -∗
    (object_type p owner -∗ WP call_three (fn_loc g) r (val_of_loc p) owner
      {{ v, ∃ new, ⌜v = val_of_loc new⌝ ∗ WP call_ptr (ml_decref env) r {{ _, Φ v }} }}) -∗
    WPs Goto "#5" {{ lookup_blocks env f, lookup_post f Φ }}.
  Proof.
    iIntros (Ha Hr Hg) "#Htype Howner Ha Hb Hc Hr Hg Ho Hd Hcall".
    lookup_jump. lookup_jump.
    iApply (wps_save_ref _ _ _ _ _ _ _ Hr with "Hd Ho Hr"). iIntros (Ho Hd) "Hd Ho Hr".
    wps_bind. iApply (wp_getter_expr _ _ _ _ _ _ _ Ha Hr Hg with "Htype Ha Hr Hg Howner").
    iIntros "Ha Hr Hg Howner".
    iApply (wp_wand with "(Hcall Howner)"). iIntros (v) "H".
    iDestruct "H" as (new ->) "Hdrop".
    iApply (wps_replace_ref _ _ _ _ _ _ _ Hd Hr with "Hd Hr"); first apply val_of_loc_n_length.
    iIntros "Hd Hr".
    iApply (wps_release_local _ _ _ _ _ _ _ Ho with "Ho Hdrop"). iIntros "Ho Hpost".
    lookup_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done. lookup_jump.
    by iApply (wps_lookup_return with "[$Ha $Hb $Hc $Hg $Ho $Hd] Hr Hpost").
  Qed.
End Getter.
