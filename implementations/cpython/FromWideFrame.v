From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Frame FromWideWord FromWideScanFrame.

Local Open Scope string_scope.

Record from_frame := FromFrame {
  ff_in : loc; ff_size : loc; ff_dst : loc; ff_max : loc; ff_pairs : loc;
  ff_byte : convert_slots; ff_short : convert_slots
}.

Definition fw_blocks e r f :=
  let schema := fw_export e WideCast in
  let a := ff_byte f in let b := ff_short f in
  let slots := [ff_in f; ff_size f; ff_dst f; cv_iter a; ff_max f;
    cv_out b; cv_until b; ff_pairs f; cv_end a; cv_until a; cv_end b;
    cv_iter b; cv_out a; cv_count a; cv_count b] in
  subst_stmt (zip ((f_args schema).*1 ++ (f_local_vars schema).*1) (val_of_loc <$> slots))
    <$> f_code (fw_export e r).

(* All but the one-unit guard are shared by both checked translations. *)
Ltac fw_jump r :=
  iApply wps_goto; [by destruct r|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  (* Each macro receives the source argument directly. Its private
     storage therefore excludes a separate start local. *)
  Definition fw_convert a :=
    (cv_iter a ↦|void*| ∗ cv_out a ↦|void*| ∗ cv_end a ↦|void*| ∗
     cv_until a ↦|void*| ∗ cv_count a ↦|it_layout i64|)%I.

  Definition fw_workers f := (fw_convert (ff_byte f) ∗ fw_convert (ff_short f))%I.
  Definition fw_space f :=
    (ff_dst f ↦|void*| ∗ ff_max f ↦|it_layout u32| ∗ ff_pairs f ↦|it_layout i64| ∗ fw_workers f)%I.

  Definition fw_args f p n := (pointer_word (ff_in f) p ∗ integer_field (ff_size f) i64 n)%I.

  Definition fw_post f (Φ : val -> iProp Σ) v :=
    (ff_in f ↦|void*| ∗ ff_size f ↦|it_layout i64| ∗ fw_space f ∗ Φ v)%I.

  Lemma fw_forget f p n Φ v : fw_args f p n -∗ fw_space f -∗ Φ v -∗ fw_post f Φ v.
  Proof.
    iIntros "[Ha Hb] $ $". iDestruct (forget_word with "Ha") as "$". by iApply forget_integer.
  Qed.

  Lemma wp_from_frame e r api p v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry api (fw_export e r) -∗
    (∀ f, fw_args f p n -∗ fw_space f -∗
      WPs Goto "#0" {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; v] with "Hfn").
    - apply val_to_of_loc.
    - destruct r; (constructor; first apply val_of_loc_n_length).
      all: constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      have Heq : (f_args (fw_export e r)).*2 = [void*; it_layout i64] by destruct r.
      rewrite Heq in Hlayout. inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? rem ? Hb Hrem]; subst. inversion Hrem; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      have Hcount : length (f_local_vars (fw_export e r)) = 13%nat by destruct r.
      rewrite Hcount in Hlen.
      destruct locals as [|d [|i [|m [|t [|u [|z [|j [|k [|l [|q [|x [|y [|w
        [|? ?]]]]]]]]]]]]]]; try discriminate.
      set f := FromFrame a b d m z (ConvertSlots a i x j k y) (ConvertSlots a q t l u w).
      iExists (fw_post f Φ). iSplitL.
      + iDestruct "Hargs" as "(Ha & Hb & _)".
        destruct r; iDestruct "Hlocals" as "(Hd & Hi & Hm & Ht & Hu & Hz & Hj & Hk &
          Hl & Hq & Hx & Hy & Hw & _)";
          iApply ("Hbody" $! f with "[Ha Hb]").
        all: try (iSplitL "Ha"; first by iFrame; iSplit; first done; iExists v; by iFrame).
        all: rewrite /fw_space /fw_workers /fw_convert /f /=; by iFrame.
      + iIntros (u') "(Ha & Hb & (Hd & Hm & Hz & (Hi & Hx & Hj & Hk & Hy) &
          (Hq & Ht & Hl & Hu & Hw)) & HΦ)".
        destruct r; rewrite /f /=; by iFrame.
  Qed.
End Frame.
