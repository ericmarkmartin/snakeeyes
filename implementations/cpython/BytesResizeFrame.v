From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell MemCopyModel UTF8FillCode
  UTF8FillFrame BytesWriterCode BytesWriterFrame BytesWriter BytesResizeCode.

Local Open Scope string_scope.

Record growth_env := GrowthEnv {
  ge_array : loc; ge_new_array : loc; ge_resize_array : loc; ge_new_bytes : loc;
  ge_start : loc; ge_size : loc; ge_resize_bytes : loc
}.

Definition growth_start e g := impl__PyBytesWriter_AsString (ge_array g) (fe_bytes e).

Definition growth_body e g :=
  impl__PyBytesWriter_Resize (ge_array g) (ge_new_array g) (ge_resize_array g)
    (fe_bytes e) (ge_new_bytes g) (ge_start g) (fe_drop e)
    (ge_size g) (ge_resize_bytes g) (fe_copy e).

Record growth_frame := GrowthFrame {
  gf_writer : loc; gf_cursor : loc; gf_request : loc;
  gf_pos : loc; gf_dest : loc; gf_capacity : loc
}.

Definition growth_blocks e g f :=
  let fn := growth_body e g in
  let slots := [gf_writer f; gf_cursor f; gf_request f; gf_pos f; gf_dest f; gf_capacity f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition growth_entries e w g :=
    (fntbl_entry (we_resize w) (growth_body e g) ∗
      fntbl_entry (ge_size g) (impl__PyBytesWriter_GetSize (ge_start g)) ∗
      fntbl_entry (ge_start g) (growth_start e g) ∗
      fntbl_entry (fe_bytes e) impl_PyBytes_AS_STRING ∗
      fntbl_entry (fe_copy e) memcpy_body ∗
      fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc (we_dec w)))%I.

  Definition growth_space f :=
    (gf_pos f ↦|it_layout i64| ∗ gf_dest f ↦|void*| ∗ gf_capacity f ↦|it_layout i64|)%I.

  Definition growth_post f (Φ : val -> iProp Σ) v :=
    (gf_writer f ↦|void*| ∗ gf_cursor f ↦|void*| ∗ gf_request f ↦|it_layout i64| ∗
      growth_space f ∗ Φ v)%I.

  Definition growth_locals f wr size pos :=
    (pointer_word (gf_writer f) wr ∗ gf_cursor f ↦|void*| ∗ gf_request f ↦|it_layout i64| ∗
      integer_field (gf_pos f) i64 pos ∗ gf_dest f ↦|void*| ∗
      integer_field (gf_capacity f) i64 size)%I.

  Lemma growth_done f wr size pos (Φ : val -> iProp Σ) v :
    growth_locals f wr size pos -∗ Φ v -∗ growth_post f Φ v.
  Proof.
    iIntros "(Ha & Hb & Hc & Hd & He & Hf) Hv".
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hd") as "Hd".
    iPoseProof (forget_integer with "Hf") as "Hf".
    rewrite /growth_post /growth_space. by iFrame.
  Qed.

  Lemma wp_growth_frame api e g wr p v n (Φ : val -> iProp Σ) :
    val_to_Z v i64 = Some n -> fntbl_entry api (growth_body e g) -∗
    (∀ f, pointer_word (gf_writer f) wr -∗ pointer_word (gf_cursor f) p -∗
      integer_field (gf_request f) i64 n -∗ growth_space f -∗
      WPs Goto "#0" {{ growth_blocks e g f, growth_post f Φ }}) -∗
    WP prepare_call api wr p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc wr; val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? more ? Hc Hmore]; subst. inversion Hmore; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hsize.
      destruct locals as [|d [|k [|l [|? ?]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hd & Hk & Hl & _)".
      set f := GrowthFrame a b c d k l.
      iExists (growth_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[$Ha] [$Hb] [Hc] [$Hd $Hk $Hl]"); [done|done|].
        iSplit; first done. iExists v. by iFrame.
      + iIntros (r) "(Ha & Hb & Hc & (Hd & Hk & Hl) & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
