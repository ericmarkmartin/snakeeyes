From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells IndexedFrame
  InitFrame GCHeader BytesNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record bytes_new_env := BytesNewEnv {
  bn_type : loc; bn_system : loc; bn_overflow : loc;
  bn_negative_msg : loc; bn_overflow_msg : loc;
  bn_set : loc; bn_alloc : loc; bn_calloc : loc; bn_init : init_env;
  bn_empty : loc; bn_hash : loc; bn_size : loc; bn_copy : loc
}.

Definition bn_runtime e := runtime_global (header_code (bn_init e)).
Definition bn_oom e := report_oom (bn_init e).

Definition bytes_size_body e :=
  impl__PyBytes_FromSize (bn_type e) (bn_overflow e) (bn_overflow_msg e)
    (bn_oom e) (bn_set e) (bn_calloc e) (bn_alloc e)
    (init_variable (bn_init e)) (bn_empty e) (bn_hash e).

Definition bytes_new_body e :=
  impl_PyBytes_FromStringAndSize (bn_system e) (bn_runtime e) (bn_negative_msg e)
    (bn_set e) (bn_size e) (bn_empty e) (bn_copy e).

Definition bytes_size_call e v :=
  Call (Val (bn_size e)) [Val v; Val (i2v 0 i32)].

Definition bytes_size_blocks e (a b c : loc) :=
  subst_stmt [("size", val_of_loc a); ("use_calloc", val_of_loc b);
    ("op", val_of_loc c)] <$> f_code (bytes_size_body e).

Definition bytes_new_blocks e (a b c : loc) :=
  indexed_blocks (bytes_new_body e) "str" "size" a b [c].

Ltac bytes_new_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Frames.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition bytes_size_post a b c Φ v :=
    (a ↦|it_layout i64| ∗ b ↦|it_layout i32| ∗ c ↦|void*| ∗ Φ v)%I.

  Definition bytes_new_post a b c Φ v :=
    (a ↦|void*| ∗ b ↦|it_layout i64| ∗ c ↦|void*| ∗ Φ v)%I.

  Lemma wp_bytes_size_frame e v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry (bn_size e) (bytes_size_body e) -∗
    (∀ a b c, integer_field a i64 n -∗ integer_field b i32 0 -∗ c ↦|void*| -∗
      WPs Goto "#0" {{ bytes_size_blocks e a b c, bytes_size_post a b c Φ }}) -∗
    WP bytes_size_call e v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc (bn_size e)) [v; i2v 0 i32] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hv). constructor; first done. constructor.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|c [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "[Hc _]".
      iExists (bytes_size_post a b c Φ). iSplitL.
      + iApply ("Hbody" with "[Ha] [Hb] Hc").
        * iSplit; first done. iExists v. by iFrame.
        * iSplit; first done. iExists (i2v 0 i32). by iFrame.
      + iIntros (r) "(Ha & Hb & Hc & Hpost)". simpl. by iFrame.
  Qed.

  Lemma wp_bytes_new_frame e api p v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry api (bytes_new_body e) -∗
    (∀ a b c, pointer_word a p -∗ integer_field b i64 n -∗ c ↦|void*| -∗
      WPs Goto "#0" {{ bytes_new_blocks e a b c, bytes_new_post a b c Φ }}) -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_indexed_frame (bytes_new_body e) "str" "size" _ _ _ _ _
      ltac:(done) ltac:(done) Hv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|? ?]]; try discriminate.
    iDestruct "Hlocals" as "[Hc _]".
    iPoseProof ("Hbody" with "[$Ha] [Hb] Hc") as "Hdo"; first done.
    { iSplit; first done. iExists v. by iFrame. }
    iApply (wps_wand with "Hdo"). iIntros (r) "(Ha & Hb & Hc & Hpost)".
    rewrite /indexed_post /indexed_locals /=. by iFrame.
  Qed.
End Frames.
