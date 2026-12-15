From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import GCNewCode GCHeader GCType GCPreHeader.

Local Open Scope string_scope.

Record gc_new_env := GCNewEnv {
  inline_size : loc;
  initialize : loc;
  initialize_env : header_env;
  load_size : loc;
  test_feature : loc;
  prefix_size : loc;
  allocate_gc : loc;
}.

Definition gc_new_body e :=
  impl__PyObject_GC_New (inline_size e) (initialize e) (load_size e)
    (test_feature e) (prefix_size e) (allocate_gc e).

Record gc_new_frame := GCNewFrame {
  type_slot : loc;
  size_slot : loc;
  prefix_slot : loc;
  result_slot : loc;
}.

Definition gc_new_blocks e f :=
  subst_stmt [("tp", val_of_loc (type_slot f)); ("size", val_of_loc (size_slot f));
    ("presize", val_of_loc (prefix_slot f)); ("op", val_of_loc (result_slot f))]
    <$> f_code (gc_new_body e).

Ltac gc_new_jump :=
  iApply wps_goto;
    [rewrite /gc_new_blocks lookup_fmap /gc_new_body; cbn [impl__PyObject_GC_New f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Size.
  Context `{!refinedcG Σ}.

  Definition gc_new_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (type_slot f ↦|void*| ∗ size_slot f ↦|it_layout u64| ∗ prefix_slot f ↦|it_layout u64| ∗
     result_slot f ↦|void*| ∗ Φ v)%I.

  Definition word_slot l (v : val) n : iProp Σ :=
    (⌜has_layout_loc l (it_layout u64) ∧ val_to_Z v u64 = Some n⌝ ∗ l ↦ v)%I.

  Definition gc_new_entries e api : iProp Σ :=
    (fntbl_entry api (gc_new_body e) ∗ initialize_entries (initialize_env e) (initialize e) ∗
     fntbl_entry (load_size e) impl__PyObject_SIZE ∗
     fntbl_entry (test_feature e) impl__PyType_HasFeature ∗
     fntbl_entry (prefix_size e) (impl__PyType_PreHeaderSize (test_feature e)))%I.

  (* The test for inline values follows both size reads. For the
     selected layouts it cannot call _PyInlineValuesSize. *)
  Lemma wp_gc_dimensions e api t flags n (Φ : val -> iProp Σ) :
    plain_gc_flags flags -> n ∈ u64 ->
    gc_new_entries e api -∗ collector_flags t flags -∗ basic_size t n -∗
    (∀ f u v, ⌜has_layout_loc (type_slot f) void*⌝ -∗ type_slot f ↦ val_of_loc t -∗
       word_slot (size_slot f) u n -∗ word_slot (prefix_slot f) v 16 -∗ result_slot f ↦|void*| -∗
       initialize_entries (initialize_env e) (initialize e) -∗
       collector_flags t flags -∗ basic_size t n -∗
       WPs Goto "#1" {{ gc_new_blocks e f, gc_new_post f Φ }}) -∗
    WP call_ptr api t {{ Φ }}.
  Proof.
    iIntros (Hplain Hn) "(Hapi & Hinit & Hsize & #Htest & Hprefix) Hflags Hbasic Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc t] with "Hapi").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|size [|prefix [|op [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hs & Hp & Ho & _)".
      set f := GCNewFrame a size prefix op.
      iExists (gc_new_post f Φ). iSplitL; last first.
      { iIntros (v) "(Ha & Hs & Hp & Ho & Hpost)". by iFrame. }
      fold (gc_new_blocks e f). gc_new_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp__PyType_PreHeaderSize with "Hprefix Htest Hflags") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hflags]".
      rewrite (plain_preheader _ Hplain) in Hv.
      iApply (wps_store _ _ _ (IntOp u64) with "Hp"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (Hp) "Hp". wps_bind.
      iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp__PyObject_SIZE _ _ _ Hn with "Hsize Hbasic") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (u) "[%Hu Hbasic]".
      iApply (wps_store _ _ _ (IntOp u64) with "Hs"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hs) "Hs". wps_bind.
      iApply (wp_gc_test _ _ _ _ inline_bit 4 _ Ha with "Htest Ha Hflags []"); first iApply wp_inline_mask.
      iIntros (r Hr) "Ha Hflags". rewrite (proj2 (proj2 Hplain)) in Hr.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. gc_new_jump.
      by iApply ("Hnext" $! f u v with "[] Ha [$Hs] [$Hp] Ho Hinit Hflags Hbasic").
  Qed.
End Size.
