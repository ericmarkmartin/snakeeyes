From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import UCS4Code UCS4Entry IntegerCell ReserveCells.

Local Open Scope string_scope.

Record ucs_env := UCSEnv {
  uc_system : loc; uc_message : loc; uc_nomem : loc; uc_malloc : loc;
  uc_data : loc; uc_length : loc; uc_unreachable : loc; uc_memcpy : loc;
  uc_short : loc; uc_kind : loc
}.

Definition ucs_body e :=
  impl_as_ucs4 (uc_system e) (uc_message e) (uc_nomem e) (uc_malloc e)
    (uc_data e) (uc_length e) (uc_unreachable e) (uc_memcpy e) (uc_short e) (uc_kind e).

(* The two expansions of _PyUnicode_CONVERT_BYTES have distinct stack slots.
   Each local survives until as_ucs4 exits, including on the error paths. *)
Record convert_slots := ConvertSlots {
  cv_start : loc; cv_iter : loc; cv_out : loc; cv_end : loc;
  cv_until : loc; cv_count : loc
}.

Record ucs_frame := UCSFrame {
  uf_string : loc; uf_target : loc; uf_cap : loc; uf_flag : loc;
  uf_kind : loc; uf_data : loc; uf_len : loc; uf_need : loc;
  uf_byte : convert_slots; uf_short : convert_slots
}.

Definition ucs_blocks e f :=
  let fn := ucs_body e in
  let a := uf_byte f in let b := uf_short f in
  let slots := [uf_string f; uf_target f; uf_cap f; uf_flag f;
    uf_kind f; cv_start a; uf_data f; cv_iter a; cv_out b; cv_until b;
    uf_len f; uf_need f; cv_end a; cv_until a; cv_end b; cv_iter b;
    cv_start b; cv_out a; cv_count a; cv_count b] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition convert_space a :=
    (cv_start a ↦|void*| ∗ cv_iter a ↦|void*| ∗ cv_out a ↦|void*| ∗
     cv_end a ↦|void*| ∗ cv_until a ↦|void*| ∗ cv_count a ↦|it_layout i64|)%I.

  Definition worker_space f := (convert_space (uf_byte f) ∗ convert_space (uf_short f))%I.

  Definition ucs_params f :=
    (uf_string f ↦|void*| ∗ uf_target f ↦|void*| ∗
     uf_cap f ↦|it_layout i64| ∗ uf_flag f ↦|it_layout i32|)%I.

  Definition header_space f :=
    (uf_kind f ↦|it_layout i32| ∗ uf_data f ↦|void*| ∗
     uf_len f ↦|it_layout i64| ∗ uf_need f ↦|it_layout i64|)%I.

  Definition ucs_post f Φ r := (ucs_params f ∗ header_space f ∗ worker_space f ∗ Φ r)%I.

  Definition ucs_args f h p cap flag :=
    (pointer_word (uf_string f) h ∗ pointer_word (uf_target f) p ∗
     integer_field (uf_cap f) i64 cap ∗ integer_field (uf_flag f) i32 flag)%I.

  Lemma wp_ucs_frame e api h p cv fv cap flag Φ :
    val_to_Z cv i64 = Some cap -> val_to_Z fv i32 = Some flag ->
    fntbl_entry api (ucs_body e) -∗
    (∀ f, ucs_args f h p cap flag -∗ header_space f -∗ worker_space f -∗
      WPs Goto "#0" {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WP transfer api h p cv fv {{ Φ }}.
  Proof.
    iIntros (Hv Hw) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc h; val_of_loc p; cv; fv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; first exact (val_to_Z_length _ _ _ Hw). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? rem ? Hb Hrem]; subst.
      inversion Hrem as [|c ? next ? Hc Hnext]; subst.
      inversion Hnext as [|d ? tail ? Hd Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|x [|s [|i [|r [|v [|n [|m [|j [|u [|l [|q [|y [|t [|z [|w
        [|? ?]]]]]]]]]]]]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
      iDestruct "Hlocals" as "(Hk & Hx & Hs & Hi & Hr & Hv & Hn & Hm & Hj & Hu & Hl &
        Hq & Hy & Ht & Hz & Hw & _)".
      set f := UCSFrame a b c d k s n m (ConvertSlots x i t j u z) (ConvertSlots y q r l v w).
      iExists (ucs_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[Ha Hb Hc Hd] [$Hk $Hs $Hn $Hm]").
        * iSplitL "Ha"; first by iFrame. iSplitL "Hb"; first by iFrame. iSplitL "Hc".
          -- iSplit; first done. iExists cv. by iFrame.
          -- iSplit; first done. iExists fv. by iFrame.
        * rewrite /worker_space /convert_space /f /=. by iFrame.
      + iIntros (v') "((Ha & Hb & Hc & Hd) & (Hk & Hs & Hn & Hm) &
          ((Hx & Hi & Ht & Hj & Hu & Hz) & (Hy & Hq & Hr & Hl & Hv & Hw)) & HΦ)".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
