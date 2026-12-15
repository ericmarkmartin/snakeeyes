From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck FeatureSizes GivenFields
  LongCode LongValue LongFields LongHelpers LongFrame LongLoop.

Local Open Scope string_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition long_entries env : iProp Σ :=
    (fntbl_entry (long_type env) impl_Py_TYPE ∗
     fntbl_entry (long_feature env) impl_PyType_HasFeature ∗
     fntbl_entry (long_compact env) impl__PyLong_IsCompact ∗
     fntbl_entry (long_compact_value env) impl_snakeeyes_compact_value ∗
     fntbl_entry (long_count env) impl__PyLong_DigitCount ∗
     fntbl_entry (long_sign env) impl_snakeeyes_digit_sign)%I.

  Definition long_digits (R : iProp Σ) p n : iProp Σ :=
    (□ (R -∗ ∃ tag ds, ⌜long_encoding tag ds n⌝ ∗
         long_cells p tag ds ∗ (long_cells p tag ds -∗ R)))%I.

  Definition long_view (R : iProp Σ) p value : iProp Σ :=
    (header_bit R p 24 (present value) ∗
     match value with None => True | Some n => long_digits R p n end)%I.

  Definition conversion_exit env frame value (Φ : val -> iProp Σ) : iProp Σ :=
    match value with
    | Some n => long_exit env frame n Φ
    | None => long_stack frame -∗ WPs Goto "#18" {{ long_blocks env frame, long_post frame Φ }}
    end%I.

  Definition long_ready frame p : iProp Σ :=
    (long_arg frame ↦|void*| ∗ digit_index frame ↦|it_layout i64| ∗
     previous_word frame ↦|it_layout u64| ∗ current_word frame ↦|it_layout u64| ∗
     long_local frame ↦ val_of_loc p ∗ current_sign frame ↦|it_layout i32|)%I.

  Lemma wps_multiple_long env frame p tag ds Φ :
    long_frame_layout frame -> digit_count tag = Z.of_nat (length ds) ->
    nonzero_sign (digit_sign tag) -> Forall digit_ok ds ->
    long_entries env -∗ long_ready frame p -∗ long_cells p tag ds -∗
    (long_cells p tag ds -∗ long_exit env frame (magnitude 0 ds * digit_sign tag) Φ) -∗
    WPs Goto "#3" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    iIntros (Hl Hlen Hs Hd) "(_ & _ & _ & _ & #Hcount & #Hsign) (Ha & Hi & Hp & Hx & Hv & Hs)
      [Htag Hds] Hexit".
    pose proof Hl as (_ & _ & _ & _ & Hv & _).
    long_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hv with "Hv"). iIntros "Hv".
    iPoseProof (read_PyLong_DigitCount with "Hcount") as "#Hsize".
    iApply ("Hsize" with "Htag"). iIntros (iv Hiv) "Htag".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hiv).
    iIntros (_) "Hi". wps_bind. iApply (wp_call_pointer _ _ _ _ Hv with "Hv"). iIntros "Hv".
    iApply (wp_digit_sign with "Hsign Htag"). iIntros (sv Hsv) "Htag".
    iApply (wps_store _ _ _ (IntOp i32) with "Hs"); first exact (val_to_Z_length _ _ _ Hsv).
    iIntros (_) "Hs". wps_bind. iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first done.
    iIntros (_) "Hx". rewrite /long_cells -Hlen.
    iApply (wps_long_loop _ _ _ ds _ _ _ _ (i2v 0 u64) 0 _ Hl Hsv Hs Hiv Hlen ltac:(done) Hd
      with "Ha Hs [$Hi $Hx $Hp $Hv] Hds").
    iIntros "Hds". by iApply ("Hexit" with "[$Htag $Hds]").
  Qed.

  Lemma wps_encoded_long env frame p tag ds n Φ :
    long_frame_layout frame -> long_encoding tag ds n ->
    long_entries env -∗ long_arg frame ↦ val_of_loc p -∗ long_locals frame -∗ long_cells p tag ds -∗
    (long_cells p tag ds -∗ long_exit env frame n Φ) -∗
    WPs Goto "#2" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    iIntros (Hl Henc) "#Hentries Ha (Hi & Hp & Hx & Hv & Hs) [Htag Hds] Hexit".
    pose proof Hl as (Ha & _ & _ & _ & Hv & _).
    iPoseProof "Hentries" as "(_ & _ & #Hcompact & #Hvalue & _)".
    long_jump. wps_bind.
    iPoseProof (read_local (long_arg frame) p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast". iApply ("Hcast" with "Ha"). iIntros "Ha".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Hv"); first apply val_of_loc_n_length.
    iIntros (_) "Hv". wps_bind. iApply (wp_call_pointer _ _ _ _ Hv with "Hv"). iIntros "Hv".
    iPoseProof (read_PyLong_IsCompact with "Hcompact") as "#Htest".
    iApply ("Htest" with "Htag"). iIntros (v Htest) "Htag". iApply (wps_if _ _ _ _ _ _ _ _ Htest).
    destruct Henc as [d Hlt Hd _|ds Hge Hlen Hs Hd].
    - rewrite (bool_decide_true _ Hlt). long_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hv with "Hv"). iIntros "Hv".
      iDestruct "Hds" as "[Hcell _]".
      iPoseProof (read_compact_value _ _ _ _ Hd with "Hvalue") as "#Hread".
      iApply ("Hread" with "[$Htag $Hcell]"). iIntros (r Hr) "[Htag Hcell]".
      iApply wps_return. iPoseProof (forget_pointer _ _ Hv with "Hv") as "Hv".
      iPoseProof ("Hexit" with "[$Htag $Hcell]") as "Hexit".
      by iApply (long_success _ _ _ _ _ Hr with "[$Ha $Hi $Hp $Hx $Hv $Hs] Hexit").
    - rewrite (bool_decide_false (tag < 16)); last lia. long_jump.
      by iApply (wps_multiple_long _ _ _ _ _ _ Hl Hlen Hs Hd
        with "Hentries [$Ha $Hi $Hp $Hx $Hv $Hs] [$Htag $Hds] Hexit").
  Qed.

  Lemma read_not_long env R a p integer :
    has_layout_loc a void* -> long_entries env -∗ header_bit R p 24 integer -∗
    reads_flag (a ↦ val_of_loc p ∗ R) (lacks_feature (long_feature env) (long_type env) 24 a)
      (negb integer).
  Proof.
    iIntros (Ha) "(#Htype & #Hfeature & _) #Hheader". iApply flag_negate.
    iIntros "!>" (Φ) "[Ha HR] HΦ".
    iDestruct ("Hheader" with "HR") as (t flags <-) "(Hobj & Hflags & Hclose)".
    iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 24 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hget") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj $Hflags]"). iIntros (v Hv) "((Ha & Hobj) & Hflags)".
    iApply ("HΦ" with "[] [$Ha Hobj Hflags Hclose]"); first done.
    by iApply ("Hclose" with "Hobj Hflags").
  Qed.

  (* The null guard is discharged solely from the readable header of a
     live argument. The conversion error blocks are still in the WP. *)
  Lemma wp_long_dispatch env f p R value (Φ : val -> iProp Σ) :
    fntbl_entry f (long_body env) -∗ long_entries env -∗ long_view R p value -∗ R -∗
    (∀ frame, R -∗ conversion_exit env frame value Φ) -∗
    WP call_ptr f p {{ Φ }}.
  Proof.
    iIntros "Hfn #Hentries [#Hheader Hdigits] HR Hexit".
    iDestruct (header_bounds with "Hheader HR") as "#Hp".
    iApply (wp_long_frame with "Hfn"); [done|done|done|].
    iIntros (frame Hl) "Ha Hlocals". have Ha := proj1 Hl.
    change (long_frame_blocks (long_body env) frame) with (long_blocks env frame).
    long_jump. wps_bind.
    iPoseProof (read_null_arg _ _ Ha with "Hp") as "#Hnull".
    iApply ("Hnull" with "Ha"). iIntros (v Hv) "Ha". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    long_jump. long_jump. wps_bind.
    iPoseProof (read_not_long _ _ _ _ _ Ha with "Hentries Hheader") as "#Htest".
    iApply ("Htest" with "[$Ha $HR]"). iIntros (u Hu) "[Ha HR]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hu).
    destruct value as [n|].
    - long_jump. iDestruct ("Hdigits" with "HR") as (tag ds Henc) "[Hcells Hclose]".
      iApply (wps_encoded_long _ _ _ _ _ _ _ Hl Henc with "Hentries Ha Hlocals Hcells").
      iIntros "Hcells". by iApply ("Hexit" with "(Hclose Hcells)").
    - iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof ("Hexit" $! frame with "HR") as "Hexit". by iApply ("Hexit" with "[$Ha $Hlocals]").
  Qed.
End Dispatch.
