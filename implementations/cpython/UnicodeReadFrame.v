From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack.
From SnakeEyes.CPython Require Import UnicodeReadCode UnicodeSized.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record char_read_env := CharReadEnv {
  cr_error : loc; cr_message : loc; cr_bad : loc; cr_set : loc;
  cr_feature : loc; cr_data : loc; cr_length : loc; cr_fetch : loc;
  cr_type : loc; cr_kind : loc
}.

Definition char_read_body e :=
  impl_PyUnicode_ReadChar (cr_error e) (cr_message e) (cr_bad e) (cr_set e)
    (cr_feature e) (cr_data e) (cr_length e) (cr_fetch e) (cr_type e) (cr_kind e).

Definition char_read_error e := text_set (cr_set e) (cr_error e) (cr_message e).

(* The generator checks both occurrences against the target's unsigned
   cast and spells out the constant that fits Caesium's integer rule. *)
Definition read_sentinel := i2v 4294967295 u32.

Lemma read_sentinel_value :
  (-1) mod (max_int u32 + 1) = max_int u32 ∧
  val_to_Z read_sentinel u32 = Some (max_int u32).
Proof. done. Qed.

Record char_frame := CharFrame {
  crf_unicode : loc; crf_index : loc; crf_kind : loc; crf_data : loc
}.

Definition char_blocks e f :=
  subst_stmt [("unicode", val_of_loc (crf_unicode f)); ("index", val_of_loc (crf_index f));
              ("kind", val_of_loc (crf_kind f)); ("data", val_of_loc (crf_data f))]
    <$> f_code (char_read_body e).

Definition crf_layout f :=
  has_layout_loc (crf_unicode f) void* ∧ has_layout_loc (crf_index f) (it_layout i64).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition crf_args f p iv := (crf_unicode f ↦ val_of_loc p ∗ crf_index f ↦ iv)%I.
  Definition crf_locals f := (crf_kind f ↦|it_layout i32| ∗ crf_data f ↦|void*|)%I.
  Definition crf_post f p iv (Φ : val -> iProp Σ) v :=
    (crf_args f p iv ∗ crf_locals f ∗ Φ v)%I.

  Lemma wp_char_frame e api p iv i Φ :
    val_to_Z iv i64 = Some i ->
    fntbl_entry api (char_read_body e) -∗
    (∀ f, ⌜crf_layout f⌝ -∗ crf_args f p iv -∗ crf_locals f -∗
      WPs Goto "#0" {{ char_blocks e f, crf_post f p iv Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "#Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|j ? other ? Hj Hother]; subst. inversion Hother; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|d [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hj & _)". iDestruct "Hlocals" as "(Hk & Hd & _)".
      set f := CharFrame a j k d. iExists (crf_post f p iv Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] [$Ha $Hj] [$Hk $Hd]"). iPureIntro. by split.
      + iIntros (v) "([Ha Hj] & [Hk Hd] & HΦ)".
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hj Hi with "Hj") as "Hj".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
