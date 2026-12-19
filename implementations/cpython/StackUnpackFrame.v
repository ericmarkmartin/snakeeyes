From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Ssize.
From SnakeEyes.CPython Require Import ReserveCells VectorDictFrame KeywordProtocol StackUnpackCode.

Local Open Scope string_scope.

Record su_symbols := StackUnpackSymbols {
  su_type_error : loc; su_message : loc; su_next : loc; su_free : loc; su_malloc : loc;
  su_tuple : loc; su_set : loc; su_type : loc; su_oom : loc; su_error : loc; su_retain : loc
}.

Definition su_body dict e :=
  impl__PyStack_UnpackDict (su_type_error e) (su_message e) (vk_size dict) (su_next e)
    (su_free e) (su_malloc e) (su_tuple e) (su_set e) (su_type e) (su_oom e)
    (su_error e) (vk_free dict) (su_retain e).

Record su_frame := StackUnpackFrame {
  su_thread : loc; su_args : loc; su_nargs : loc; su_kwargs : loc; su_out : loc;
  su_i : loc; su_max : loc; su_pos : loc; su_index : loc; su_nkw : loc;
  su_names : loc; su_key : loc; su_mask : loc; su_kwstack : loc; su_value : loc; su_stack : loc
}.

Definition su_blocks dict e f :=
  subst_stmt [("tstate", val_of_loc (su_thread f)); ("args", val_of_loc (su_args f));
    ("nargs", val_of_loc (su_nargs f)); ("kwargs", val_of_loc (su_kwargs f));
    ("p_kwnames", val_of_loc (su_out f)); ("i", val_of_loc (su_i f));
    ("maxnargs", val_of_loc (su_max f)); ("pos", val_of_loc (su_pos f));
    ("pos_index", val_of_loc (su_index f)); ("nkwargs", val_of_loc (su_nkw f));
    ("kwnames", val_of_loc (su_names f)); ("key", val_of_loc (su_key f));
    ("keys_are_strings", val_of_loc (su_mask f)); ("kwstack", val_of_loc (su_kwstack f));
    ("value", val_of_loc (su_value f)); ("stack", val_of_loc (su_stack f))]
    <$> f_code (su_body dict e).

Ltac su_jump :=
  iApply wps_goto; [rewrite /su_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition su_params f t src (n : nat) k slot :=
    (pointer_word (su_thread f) t ∗ pointer_word (su_args f) src ∗
      number (su_nargs f) (Z.of_nat n) ∗ pointer_word (su_kwargs f) k ∗
      pointer_word (su_out f) slot)%I.

  Definition su_args_clear f :=
    (su_thread f ↦|void*| ∗ su_args f ↦|void*| ∗ su_nargs f ↦|it_layout i64| ∗
      su_kwargs f ↦|void*| ∗ su_out f ↦|void*|)%I.

  Definition su_copy_vars f :=
    (su_i f ↦|it_layout i64| ∗ su_pos f ↦|it_layout i64| ∗ su_index f ↦|it_layout i64| ∗
      su_key f ↦|void*| ∗ su_mask f ↦|it_layout u64| ∗ su_kwstack f ↦|void*| ∗
      su_value f ↦|void*|)%I.

  Definition su_temps f :=
    (su_max f ↦|it_layout i64| ∗ su_nkw f ↦|it_layout i64| ∗ su_names f ↦|void*| ∗
      su_stack f ↦|void*| ∗ su_copy_vars f)%I.

  Definition su_post f (Φ : val -> iProp Σ) r :=
    (su_args_clear f ∗ su_temps f ∗ Φ r)%I.

  Lemma su_forget f t src n k slot :
    su_params f t src n k slot -∗ su_args_clear f.
  Proof.
    iIntros "(Ht & Ha & Hn & Hk & Ho)".
    iPoseProof (forget_word with "Ht") as "$".
    iPoseProof (forget_word with "Ha") as "$".
    iPoseProof (number_layout with "Hn") as "$".
    iPoseProof (forget_word with "Hk") as "$".
    by iApply (forget_word with "Ho").
  Qed.

  Lemma wp_su_frame dict e t src v k slot n Φ :
    val_to_Z v i64 = Some (Z.of_nat n) ->
    fntbl_entry (vk_unpack dict) (su_body dict e) -∗
    (∀ f, su_params f t src n k slot -∗ su_temps f -∗
      WPs Goto "#0" {{ su_blocks dict e f, su_post f Φ }}) -∗
    WP kw_unpack_call dict t src v k slot {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc (vk_unpack dict))
      [val_of_loc t; val_of_loc src; v; val_of_loc k; val_of_loc slot] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params locals Hlayout) "Hparams Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst.
      inversion Hdx as [|h ? ex ? Hh Hex]; subst. inversion Hex; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|lim [|pos [|j [|m [|names [|key [|mask [|kw [|u [|s [|? ?]]]]]]]]]]]];
        try discriminate.
      iDestruct "Hparams" as "(Ha & Hb & Hc & Hd & Hh & _)".
      iDestruct "Hlocals" as
        "(Hi & Hl & Hp & Hj & Hm & Hnames & Hkey & Hmask & Hkw & Hu & Hs & _)".
      set f := StackUnpackFrame a b c d h i lim pos j m names key mask kw u s.
      iExists (su_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[Ha Hb Hc Hd Hh] [-]").
        * iFrame "Ha Hb Hd Hh". repeat (iSplit; first done).
          iSplitL "Hc"; last done. iExists v. by iFrame.
        * by iFrame.
      + iIntros (r) "((Ha & Hb & Hc & Hd & Hh) &
          (Hl & Hm & Hnames & Hs & Hi & Hp & Hj & Hkey & Hmask & Hkw & Hu) & Hpost)".
        simpl. by iFrame.
  Qed.
End Frame.
