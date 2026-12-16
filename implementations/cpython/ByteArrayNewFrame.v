From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack.
From SnakeEyes.CPython Require Import IndexedFrame ReserveCells IntegerCell InitFrame
  ObjectNewBody ByteArrayNewCode.
Require SnakeEyes.CPython.ByteArrayViewCode SnakeEyes.CPython.ObjectDropCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record array_new_env := ArrayNewEnv {
  an_type : loc; an_system : loc; an_negative : loc; an_set : loc;
  an_malloc : loc; an_dec : loc; an_new : loc; an_object : object_new_env;
  an_copy : loc
}.

Definition an_init e := on_init (an_object e).
Definition an_oom e := report_oom (an_init e).

Definition array_new_body e :=
  impl_PyByteArray_FromStringAndSize (an_type e) (an_system e) (an_negative e)
    (an_oom e) (an_set e) (an_malloc e) (an_dec e) (InitFrame.set_size (an_init e))
    (an_new e) (an_copy e).

Definition array_new_blocks e (a b c d : loc) :=
  indexed_blocks (array_new_body e) "bytes" "size" a b [c;d].

Lemma array_new_layout :
  struct_bytearrayobject = ByteArrayViewCode.struct_bytearrayobject ∧
  struct__typeobject = ObjectDropCode.struct__typeobject ∧
  impl_Py_TYPE = ObjectDropCode.impl_Py_TYPE.
Proof. split; first by apply struct_layout_eq. split; first by apply struct_layout_eq. done. Qed.

Ltac array_new_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition array_new_post a b c d Φ v :=
    (a ↦|void*| ∗ b ↦|it_layout i64| ∗ c ↦|it_layout i64| ∗ d ↦|void*| ∗ Φ v)%I.

  Lemma wp_array_new_frame e api src v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry api (array_new_body e) -∗
    (∀ a b c d, pointer_word a src -∗ integer_field b i64 n -∗
      c ↦|it_layout i64| -∗ d ↦|void*| -∗
      WPs Goto "#0" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}) -∗
    WP call_index api src v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_indexed_frame (array_new_body e) "bytes" "size" _ _ _ _ _
      eq_refl eq_refl Hv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|d [|? ?]]]; try discriminate.
    iDestruct "Hlocals" as "(Hc & Hd & _)".
    iPoseProof ("Hbody" with "[$Ha] [Hb] Hc Hd") as "Hdo"; first done.
    { iSplit; first done. iExists v. by iFrame. }
    iApply (wps_wand with "Hdo"). iIntros (r) "(Ha & Hb & Hc & Hd & Hpost)".
    rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.
End Frame.
