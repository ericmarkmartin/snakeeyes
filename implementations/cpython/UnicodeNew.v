From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import UnicodeNewFrame UnicodeClass UnicodeNewArithmetic
  UnicodeAllocation UnicodeNewRequest UnicodeNewObject.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section New.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition new_malloc e n Φ c :=
    (∀ v, ⌜val_to_Z v u64 = Some (allocation_size c n)⌝ -∗
      WP Call (Val (nu_malloc e)) [Val v] {{ unicode_space (new_nomemory e Φ)
        (λ p, new_object e p c n Φ) }})%I.

  Definition new_route e n m Φ := new_request e n m (new_malloc e n Φ) Φ.

  Lemma wp_cast_space v R K Φ :
    unicode_space R K v -∗ (unicode_space R K v -∗ Φ v) -∗
    WP UnOp (CastOp PtrOp) PtrOp (Val v) {{ Φ }}.
  Proof.
    iIntros "Hspace Hnext".
    iAssert (⌜is_Some (val_to_loc v)⌝)%I as %[p Hp].
    { iDestruct "Hspace" as "[[%Hv _]|(%p & [%Hv _] & _)]".
      - by iPureIntro; exists NULL_loc.
      - iPureIntro. exists p. subst v. apply val_to_of_loc. }
    iApply (wp_cast_loc _ _ _ _ Hp). iNext. by iApply "Hnext".
  Qed.

  Lemma new_allocate e n Φ c :
    new_malloc e n Φ c -∗ new_ready e n Φ c.
  Proof.
    iIntros "Hmalloc" (f [Hn Hlimit]) "Hm (Ho & Hu & Hd) (Hn & Hk & Ha) Hsz".
    new_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_allocation_expr _ _ _ _ Hn Hlimit with "Hn Hsz"). iIntros (x Hx) "Hn Hlen".
    iApply (wp_wand with "(Hmalloc [//])"). iIntros (v) "Hspace".
    iApply (wp_cast_space with "Hspace"). iIntros "Hspace".
    iApply (wps_unicode_space with "Ho Hspace"). iSplit.
    - iIntros "Ho Hoom". new_jump. wps_bind.
      iApply (wp_wand with "Hoom"). iIntros (r) "Hout".
      iDestruct (forget_parameters f c n with "[$Hn $Hk $Ha]") as "Hparams".
      iApply wps_return. by iFrame.
    - iIntros (p [_ Ho]) "Ho Hinit". new_jump.
      by iApply (wps_new_object _ _ _ c n _ Ho with "Hm Hlen [$Hn $Hk $Ha] Ho Hu Hd Hinit").
  Qed.

  (* The caller provides the actual reachable helper calls, including
     allocation of the computed byte count. All layout decisions and
     field writes after initialization are executed by this body. *)
  Theorem wp_PyUnicode_New e api v u n m Φ :
    val_to_Z v i64 = Some n -> val_to_Z u u32 = Some m ->
    fntbl_entry api (new_body e) -∗ new_route e n m Φ -∗
    WP Call (Val api) [Val v; Val u] {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "Hfn Hrun".
    iApply (wp_new_request _ _ _ _ _ _ _ Hv Hu with "Hfn").
    rewrite /new_route /new_request /new_attempt.
    repeat case_decide; try done. by iApply new_allocate.
  Qed.
End New.
