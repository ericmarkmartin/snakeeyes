From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeCopyCode.

Local Open Scope string_scope.

Record cc_symbols := CCSymbols {
  cc_worker : loc; cc_data : loc; cc_ascii : loc; cc_limit : loc;
  cc_read : loc; cc_write : loc; cc_unreachable : loc;
  cc_memcpy : loc; cc_kind : loc; cc_scan : loc
}.

Definition cc_body e :=
  impl__copy_characters (cc_data e) (cc_ascii e) (cc_limit e)
    (cc_read e) (cc_write e) (cc_unreachable e) (cc_memcpy e) (cc_kind e) (cc_scan e).

Definition cc_call e (dst : loc) iv (src : loc) jv nv check :=
  Call (Val (cc_worker e)) [Val dst; Val iv; Val src; Val jv; Val nv; Val check].

Record cc_frame := CCFrame {
  cc_to : loc; cc_i : loc; cc_from : loc; cc_j : loc; cc_n : loc; cc_check : loc;
  cc_slot : nat -> loc
}.

Definition cc_slots s := cc_slot s <$> seq 0 38.
Definition cc_to_kind s := cc_slot s 0.
Definition cc_to_data s := cc_slot s 13.
Definition cc_from_data s := cc_slot s 28.
Definition cc_from_kind s := cc_slot s 36.

Definition cc_args :=
  [("to", void*); ("to_start", it_layout i64); ("from", void*);
   ("from_start", it_layout i64); ("how_many", it_layout i64); ("check_maxchar", it_layout i32)].

Definition cc_blocks_of fn s :=
  subst_stmt ([("to", val_of_loc (cc_to s)); ("to_start", val_of_loc (cc_i s));
    ("from", val_of_loc (cc_from s)); ("from_start", val_of_loc (cc_j s));
    ("how_many", val_of_loc (cc_n s)); ("check_maxchar", val_of_loc (cc_check s))] ++
    zip (f_local_vars fn).*1 (val_of_loc <$> cc_slots s)) <$> f_code fn.

Definition cc_blocks e s := cc_blocks_of (cc_body e) s.

(* Express stack locations by their actual order in the generated
   declaration list. This keeps the unused conversion-loop variables
   outside the proof of an equal-width copy. *)
Lemma cc_slots_exact (locals : list loc) :
  length locals = 38%nat ->
  (λ i, default NULL_loc (locals !! i)) <$> seq 0 38 = locals.
Proof.
  intros Hlen. apply list_eq. intros i. rewrite list_lookup_fmap.
  destruct (decide (i < 38)%nat) as [Hi|Hi].
  - rewrite (lookup_seq_lt _ _ _ Hi) /=.
    destruct (lookup_lt_is_Some_2 locals i ltac:(lia)) as [l Hl]. by rewrite Hl.
  - by rewrite (lookup_seq_ge 0 38 i ltac:(lia)) (lookup_ge_None_2 locals i ltac:(lia)).
Qed.

Ltac cc_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition cc_args_at s dst i src j n check :=
    (pointer_word (cc_to s) dst ∗ integer_field (cc_i s) i64 i ∗
      pointer_word (cc_from s) src ∗ integer_field (cc_j s) i64 j ∗
      integer_field (cc_n s) i64 n ∗ integer_field (cc_check s) i32 check)%I.

  Definition cc_closed s :=
    (cc_to s ↦|void*| ∗ cc_i s ↦|it_layout i64| ∗ cc_from s ↦|void*| ∗
      cc_j s ↦|it_layout i64| ∗ cc_n s ↦|it_layout i64| ∗ cc_check s ↦|it_layout i32|)%I.

  Definition cc_temps_of fn s :=
    ([∗ list] l; v ∈ cc_slots s; f_local_vars fn, l ↦|v.2|)%I.

  Definition cc_post_of fn s Φ v := (cc_closed s ∗ cc_temps_of fn s ∗ Φ v)%I.

  Lemma wp_cc_frame_body fn e dst iv i src jv j nv n cv check Φ :
    f_args fn = cc_args -> f_init fn = "#0" -> length (f_local_vars fn) = 38%nat ->
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    val_to_Z nv i64 = Some n -> val_to_Z cv i32 = Some check ->
    fntbl_entry (cc_worker e) fn -∗
    (∀ s, cc_args_at s dst i src j n check -∗ cc_temps_of fn s -∗
      WPs Goto "#0" {{ cc_blocks_of fn s, cc_post_of fn s Φ }}) -∗
    WP cc_call e dst iv src jv nv cv {{ Φ }}.
  Proof.
    iIntros (Hargs Hinit Hsize Hi Hj Hn Hcv) "Hfn Hnext".
    iApply (wp_call (val_of_loc (cc_worker e))
      [val_of_loc dst; iv; val_of_loc src; jv; nv; cv] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hi).
      constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hj).
      constructor; first exact (val_to_Z_length _ _ _ Hn).
      constructor; [exact (val_to_Z_length _ _ _ Hcv)|constructor].
    - rewrite Hargs Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? l1 ? Ha H1]; subst.
      inversion H1 as [|b ? l2 ? Hb H2]; subst.
      inversion H2 as [|c ? l3 ? Hc H3]; subst.
      inversion H3 as [|d ? l4 ? Hd H4]; subst.
      inversion H4 as [|k ? l5 ? Hk H5]; subst.
      inversion H5 as [|z ? l6 ? Hz H6]; subst. inversion H6; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      set s := CCFrame a b c d k z (λ i, default NULL_loc (locals !! i)).
      have Hslots : cc_slots s = locals by apply cc_slots_exact; rewrite Hlen.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & Hk & Hz & _)".
      iExists (cc_post_of fn s Φ). iSplitL.
      + iPoseProof ("Hnext" $! s with "[Ha Hb Hc Hd Hk Hz] [Hlocals]") as "Hrun".
        { rewrite /cc_args_at /s /=. by iFrame. }
        { by rewrite /cc_temps_of Hslots. }
        by rewrite /cc_blocks_of Hslots /cc_args /s /=.
      + iIntros (v) "(Hargs & Hlocals & Hout)". rewrite /cc_temps_of Hslots.
        iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & Hk & Hz)".
        rewrite /cc_args /s /=. by iFrame.
  Qed.

  Definition cc_temps e s := cc_temps_of (cc_body e) s.
  Definition cc_post e s := cc_post_of (cc_body e) s.

  Lemma wp_cc_frame e dst iv i src jv j nv n cv check Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    val_to_Z nv i64 = Some n -> val_to_Z cv i32 = Some check ->
    fntbl_entry (cc_worker e) (cc_body e) -∗
    (∀ s, cc_args_at s dst i src j n check -∗ cc_temps e s -∗
      WPs Goto "#0" {{ cc_blocks e s, cc_post e s Φ }}) -∗
    WP cc_call e dst iv src jv nv cv {{ Φ }}.
  Proof. by apply (wp_cc_frame_body (cc_body e)). Qed.

  Lemma close_cc_args s dst i src j n check :
    cc_args_at s dst i src j n check -∗ cc_closed s.
  Proof.
    iIntros "(Ha & Hb & Hc & Hd & Hk & Hz)".
    iDestruct (forget_word with "Ha") as "Ha".
    iDestruct (forget_word with "Hc") as "Hc".
    iDestruct (forget_integer with "Hb") as "Hb".
    iDestruct (forget_integer with "Hd") as "Hd".
    iDestruct (forget_integer with "Hk") as "Hk".
    iDestruct (forget_integer with "Hz") as "Hz". by iFrame.
  Qed.
End Frame.
