From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import VectorDispatchFrame MakeTpCallCode.

Local Open Scope string_scope.

(* Keep the code symbols independent of the particular ABI chosen
   for a tp_call implementation. The call site uses ternaryfunc. *)
Record mt_symbols := MakeTpCallSymbols {
  mt_message : loc; mt_tuple_size : loc; mt_feature : loc; mt_dec : loc;
  mt_type : loc; mt_asdict : loc; mt_from_array : loc; mt_check : loc;
  mt_enter : loc; mt_leave : loc; mt_invalid : loc
}.

Definition mt_body e :=
  impl__PyObject_MakeTpCall (mt_message e) (mt_tuple_size e) (mt_feature e)
    (mt_dec e) (mt_type e) (mt_asdict e) (mt_from_array e) (mt_check e)
    (mt_enter e) (mt_leave e) (mt_invalid e).

Record mt_frame := MakeTpCallFrame {
  mt_thread : loc; mt_callable : loc; mt_args : loc; mt_count : loc; mt_keywords : loc;
  mt_result : loc; mt_call : loc; mt_tuple : loc; mt_dict : loc
}.

Definition mt_blocks e f :=
  subst_stmt [("tstate", val_of_loc (mt_thread f)); ("callable", val_of_loc (mt_callable f));
    ("args", val_of_loc (mt_args f)); ("nargs", val_of_loc (mt_count f));
    ("keywords", val_of_loc (mt_keywords f)); ("result", val_of_loc (mt_result f));
    ("call", val_of_loc (mt_call f)); ("argstuple", val_of_loc (mt_tuple f));
    ("kwdict", val_of_loc (mt_dict f))] <$> f_code (mt_body e).

Definition mt_layout f :=
  has_layout_loc (mt_thread f) void* ∧ has_layout_loc (mt_callable f) void* ∧
  has_layout_loc (mt_args f) void* ∧ has_layout_loc (mt_count f) (it_layout i64) ∧
  has_layout_loc (mt_keywords f) void* ∧ has_layout_loc (mt_result f) void* ∧
  has_layout_loc (mt_call f) void* ∧ has_layout_loc (mt_tuple f) void* ∧
  has_layout_loc (mt_dict f) void*.

Ltac mt_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition mt_args_area f :=
    (mt_args f ↦|void*| ∗ mt_count f ↦|it_layout i64|)%I.

  Definition mt_locals f :=
    (mt_result f ↦|void*| ∗ mt_call f ↦|void*| ∗ mt_tuple f ↦|void*| ∗ mt_dict f ↦|void*|)%I.

  Definition mt_post f (Φ : val -> iProp Σ) v :=
    (mt_thread f ↦|void*| ∗ mt_callable f ↦|void*| ∗ mt_args_area f ∗
      mt_keywords f ↦|void*| ∗ mt_locals f ∗ Φ v)%I.

  Lemma wp_mt_frame e api t p a n count k (Φ : val -> iProp Σ) :
    val_to_Z n i64 = Some count ->
    fntbl_entry api (mt_body e) -∗
    (∀ f, ⌜mt_layout f⌝ -∗ mt_thread f ↦ val_of_loc t -∗ mt_callable f ↦ val_of_loc p -∗
      mt_args f ↦ val_of_loc a -∗ mt_count f ↦ n -∗ mt_keywords f ↦ val_of_loc k -∗
      mt_locals f -∗ WPs Goto "#0" {{ mt_blocks e f, mt_post f Φ }}) -∗
    WP vector_invoke api t p a n k {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc p; val_of_loc a; n; val_of_loc k] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|u ? ux ? Hu Hux]; subst.
      inversion Hux as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst.
      inversion Hdx as [|h ? hx ? Hh Hhx]; subst. inversion Hhx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|fn [|tuple [|dict [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Hu & Hb & Hc & Hd & Hh & _)".
      iDestruct "Hlocals" as "(Hr & Hf & Hy & Hz & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hf") as %Hf.
      iDestruct (heap_mapsto_layout_has_layout with "Hy") as %Hy.
      iDestruct (heap_mapsto_layout_has_layout with "Hz") as %Hz.
      set f := MakeTpCallFrame u b c d h res fn tuple dict.
      iExists (mt_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] Hu Hb Hc Hd Hh [$Hr $Hf $Hy $Hz]").
        iPureIntro. by repeat split.
      + iIntros (r) "(Hu & Hb & (Hc & Hd) & Hh & (Hr & Hf & Hy & Hz) & Hpost)".
        simpl. by iFrame.
  Qed.
End Frame.
