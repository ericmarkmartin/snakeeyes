From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeNewCode UnicodeClass IntegerCell.

Local Open Scope string_scope.

Record new_env := NewEnv {
  nu_system : loc; nu_type : loc; nu_bad_maximum : loc; nu_bad_size : loc;
  nu_nomemory : loc; nu_setstring : loc; nu_malloc : loc; nu_init : loc;
  nu_store : loc; nu_empty : loc
}.

Definition new_body e :=
  impl_PyUnicode_New (nu_system e) (nu_type e) (nu_bad_maximum e) (nu_bad_size e)
    (nu_nomemory e) (nu_setstring e) (nu_malloc e) (nu_init e) (nu_store e) (nu_empty e).

Record new_frame := NewFrame {
  nu_size : loc; nu_max : loc; nu_kind : loc; nu_header : loc; nu_obj : loc;
  nu_unicode : loc; nu_data : loc; nu_width : loc; nu_ascii : loc
}.

Definition new_blocks e f :=
  let fn := new_body e in
  let slots := [nu_size f; nu_max f; nu_kind f; nu_header f; nu_obj f;
                nu_unicode f; nu_data f; nu_width f; nu_ascii f] in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1) (val_of_loc <$> slots))
    <$> f_code fn.

Ltac new_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition new_pointers f :=
    (nu_obj f ↦|void*| ∗ nu_unicode f ↦|void*| ∗ nu_data f ↦|void*|)%I.

  Definition new_lengths f :=
    (nu_header f ↦|it_layout i64| ∗ nu_width f ↦|it_layout i64|)%I.

  Definition new_values f :=
    (nu_size f ↦|it_layout i64| ∗ nu_kind f ↦|it_layout i32| ∗ nu_ascii f ↦|it_layout i32|)%I.

  Definition new_locals f :=
    (nu_max f ↦|it_layout u32| ∗ new_pointers f ∗ new_lengths f ∗ new_values f)%I.

  Definition new_post f (Φ : val -> iProp Σ) v := (new_locals f ∗ Φ v)%I.

  Definition new_parameters f c n :=
    (integer_field (nu_size f) i64 n ∗ integer_field (nu_kind f) i32 (class_kind c) ∗
      integer_field (nu_ascii f) i32 (bool_to_Z (class_ascii c)))%I.

  Definition new_sizes f c :=
    (integer_field (nu_header f) i64 (class_header c) ∗
      integer_field (nu_width f) i64 (class_kind c))%I.

  Lemma forget_parameters f c n : new_parameters f c n -∗ new_values f.
  Proof.
    iIntros "(Hn & Hk & Ha)".
    iDestruct (forget_integer with "Hn") as "Hn".
    iDestruct (forget_integer with "Hk") as "Hk".
    iDestruct (forget_integer with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma forget_sizes f c : new_sizes f c -∗ new_lengths f.
  Proof.
    iIntros "[Hh Hw]". iDestruct (forget_integer with "Hh") as "Hh".
    iDestruct (forget_integer with "Hw") as "Hw". by iFrame.
  Qed.

  Lemma wp_new_frame e api v u n m Φ :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    fntbl_entry api (new_body e) -∗
    (∀ f, integer_field (nu_size f) i64 n -∗ integer_field (nu_max f) u32 m -∗
      nu_kind f ↦|it_layout i32| -∗ nu_ascii f ↦|it_layout i32| -∗
      new_lengths f -∗ new_pointers f -∗
      WPs Goto "#0" {{ new_blocks e f, new_post f Φ }}) -∗
    WP Call (Val api) [Val v; Val u] {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [v; u] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; first exact (val_to_Z_length _ _ _ Hu). constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|h [|o [|p [|d [|w [|x [|? ?]]]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)".
      iDestruct "Hlocals" as "(Hk & Hh & Ho & Hp & Hd & Hw & Hx & _)".
      set f := NewFrame a b k h o p d w x.
      iExists (new_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[Ha] [Hb] Hk Hx [$Hh $Hw] [$Ho $Hp $Hd]").
        * iSplit; first done. iExists v. by iFrame.
        * iSplit; first done. iExists u. by iFrame.
      + iIntros (r) "((Hb & (Ho & Hp & Hd) & (Hh & Hw) & Ha & Hk & Hx) & HΦ)".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
