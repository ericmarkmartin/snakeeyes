From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields Probe UTF8ViewFlags UTF8ViewFields UnicodeClass
  UnicodeState UnicodeRecord UnicodePayload UnicodeResizeGuard UnicodeMoveFrame
  UnicodeMoveCache UnicodeCacheCheck.
Require SnakeEyes.CPython.UTF8ViewCode SnakeEyes.CPython.UnicodeMoveCode.

Definition um_flags e := ViewFlags (um_ascii e) (ur_is_compact (um_resize e)) (um_inline e).

Section Empty.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition um_cache_entries e :=
    (view_flag_entries (um_flags e) ∗
      fntbl_entry (um_has e) (UnicodeMoveCode.impl__PyUnicode_HAS_UTF8_MEMORY
        (um_data e) (um_inline e) (um_cache e)) ∗
      fntbl_entry (um_cache e) UTF8ViewCode.impl__PyUnicode_UTF8)%I.

  Lemma um_inline_from e p n P :
    view_flag_entries (um_flags e) -∗ state_access p n P -∗
    reads_flag P (call_ptr (um_inline e) p) (utf8_inline n).
  Proof.
    iIntros "#Hfn #Hstate !>" (Φ) "HP Hnext".
    iPoseProof (wp_PyUnicode_IS_COMPACT_ASCII_from with "Hstate Hfn HP") as "Htest".
    iApply (wp_wand with "Htest"). iIntros (v) "[-> HP]".
    iApply ("Hnext" with "[] HP"). by rewrite i2v_bool_Some.
  Qed.

  Lemma um_empty_view api p c n :
    class_ascii c = false ->
    fntbl_entry api UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    reads_ptr (initialized_record p c n) (call_ptr api p) NULL_loc.
  Proof.
    iIntros (Ha) "#Hfn !>". iIntros (Φ) "(#Hb & Hflags & Hz & Hcache) Hnext".
    iEval (rewrite /new_extent Ha) in "Hb".
    iEval (rewrite Ha) in "Hcache".
    iDestruct "Hcache" as "[Hlen Hptr]".
    iPoseProof (wp__PyUnicode_UTF8 _ _ NULL_loc with "Hfn Hb Hptr") as "Hread".
    iApply (wp_wand with "Hread"). iIntros (v) "[-> Hptr]".
    iApply "Hnext". rewrite /initialized_record /initialized_trailer /new_extent Ha.
    by iFrame "Hb Hflags Hz Hlen Hptr".
  Qed.

  (* Compact ASCII has no field at +48. In the other classes
     the constructor installs a NULL cache and zero byte count. *)
  Lemma read_um_empty e p c n :
    um_cache_entries e -∗
    reads_flag (initialized_record p c n) (call_ptr (um_has e) p) false.
  Proof.
    have Hno : cache_separate (utf8_inline (class_state c)) NULL_loc NULL_loc = false.
    { rewrite /cache_separate (bool_decide_false (NULL_loc ≠ NULL_loc)); last by intros H; apply H.
      by destruct (utf8_inline (class_state c)). }
    rewrite -Hno. iIntros "(#Hflags & #Hfn & #Hget)".
    iApply (read__PyUnicode_HAS_UTF8_MEMORY with "Hfn []").
    iSplit.
    - iApply (um_inline_from with "Hflags []"). iApply state_access_initialized.
    - iIntros "!> %Hinline". iSplit.
      + iApply (um_empty_view with "Hget"). by destruct c.
      + iIntros "!> %Hnz". done.
  Qed.

  Lemma um_purge_empty e p c n R :
    um_cache_entries e -∗ initialized_record p c n -∗
    (initialized_record p c n -∗ R) -∗ um_purge e p R.
  Proof.
    iIntros "Hentries Hrecord Hnext". iExists (initialized_record p c n), false.
    iFrame "Hrecord Hnext". by iApply read_um_empty.
  Qed.
End Empty.
