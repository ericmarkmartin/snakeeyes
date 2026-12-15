From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Reference VectorCount VectorArray VectorCall.
From SnakeEyes.CPython Require Import Probe VectorFields VectorDispatchFrame VectorPaths VectorDispatch.

Section Bridge.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable env : vector_symbols.
  Variable t : loc.
  Variable resolve : W -> Id -> option addr.

  Local Notation params := (arguments receiver address FunctionEntry).
  Local Notation shape := (ready m FunctionEntry).
  Local Notation invoke := (vector_function (methods m) (keyword_call m)).
  Local Notation route := (dispatch (calls m)).

  Definition vector_target_access : iProp Σ :=
    (□ ∀ p f w, receiver p f -∗ runtime w None -∗
      ⌜is_Some (resolve w f) ↔ route w f = VectorCall⌝ ∗
      ∃ info, vector_fields p (resolve w f) info ∗
      (vector_fields p (resolve w f) info -∗ receiver p f ∗ runtime w None))%I.

  Definition vector_callbacks : iProp Σ :=
    (□ ∀ fn p fr f names a w, ⌜resolve w f = Some fn⌝ -∗ ⌜shape w f names a⌝ -∗
      receiver p f -∗ params fr names a -∗ runtime w None -∗
      WP invoke_vector (fn_loc fn) (p, fr) {{ v,
        receiver p f ∗ params fr names a ∗ object_post runtime owned (invoke f a w) v }})%I.

  Definition vector_fallback : iProp Σ :=
    (□ ∀ p fr f names a w n, ⌜resolve w f = None⌝ -∗ ⌜shape w f names a⌝ -∗
      ⌜route w f ≠ VectorCall⌝ -∗ ⌜saved_pointer fr = None⌝ -∗
      ⌜val_to_Z n i64 = Some (Z.of_nat (positional_count a))⌝ -∗
      receiver p f -∗ params fr names a -∗ runtime w None -∗
      WP vector_invoke (vc_fallback env) t p (values_pointer fr) n (names_pointer fr) {{ v,
        receiver p f ∗ params fr names a ∗ object_post runtime owned (direct m f a w) v }})%I.

  Definition vector_tstate_spec api : iProp Σ :=
    (□ ∀ p fr f names a w, ⌜shape w f names a⌝ -∗
      receiver p f -∗ params fr names a -∗ runtime w None -∗
      WP vector_invoke api t p (values_pointer fr) (nargsf fr) (names_pointer fr) {{ v,
        receiver p f ∗ params fr names a ∗ object_post runtime owned (direct m f a w) v }})%I.

  Definition ordinary_frame fr (a : vector_args Id) :=
    VectorFrame (values_pointer fr) (i2v (Z.of_nat (positional_count a)) u64)
      (names_pointer fr) (read_share fr) None.

  (* The fallback receives no offset bit. Keep the entire writable
     prefix with the caller while lending the ordinary argument cells. *)
  Lemma loan_ordinary_frame fr names a :
    params fr names a -∗
    params (ordinary_frame fr a) names a ∗
      (params (ordinary_frame fr a) names a -∗ params fr names a).
  Proof.
    iIntros "(%Hcount & Hnames & Hrefs & Hcells)".
    have [[Hlt Hv] Hq] := Hcount.
    have Hn : Z.of_nat (positional_count a) ∈ u64.
    { change (0 ≤ Z.of_nat (positional_count a) ≤ 18446744073709551615).
      change (Z.of_nat (positional_count a) < 9223372036854775808) in Hlt. lia. }
    have Hraw : framed_count (ordinary_frame fr a) (Z.of_nat (positional_count a)).
    { split; first done. rewrite /ordinary_frame /=.
      destruct (val_of_Z_is_Some None u64 _ Hn) as [u Hu].
      rewrite /i2v Hu. by eapply val_to_of_Z. }
    destruct fr as [arr v keys q [old|]].
    - iDestruct "Hcells" as "[Hprefix Hcells]". iSplitR "Hprefix".
      + by iFrame.
      + iIntros "(_ & $ & $ & Hcells)". by iFrame.
    - iSplitL; first by iFrame. iIntros "(_ & $ & $ & $)". done.
  Qed.

  Theorem wp_vector_tstate :
    vd_entries runtime owned env t -∗ vector_target_access -∗
    vector_callbacks -∗ vector_fallback -∗ vector_tstate_spec (vc_dispatch env).
  Proof.
    iIntros "#Hentries #Haccess #Hcallback #Hfallback !>" (p fr f names a w Hready) "Hp Hargs Hw".
    iAssert (⌜framed_count fr (Z.of_nat (positional_count a))⌝)%I as %[Hlt Hv].
    { iDestruct "Hargs" as "[%Hframe _]". by iPureIntro; apply Hframe. }
    iDestruct ("Haccess" with "Hp Hw") as "[%Hroute Hfields]".
    iDestruct "Hfields" as (info) "[Hview Hclose]".
    iApply (wp__PyObject_VectorcallTstate _ _ _ _ _ _ _ _ _ _ Hv with "Hentries").
    iExists (resolve w f), info. iFrame "Hview". iIntros "Hview".
    iDestruct ("Hclose" with "Hview") as "[Hp Hw]".
    destruct (resolve w f) as [fn|] eqn:Htarget.
    - have Hvector : route w f = VectorCall by apply Hroute; eexists.
      iPoseProof ("Hcallback" $! fn p fr f names a w with "[] [] Hp Hargs Hw") as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (r) "(Hp & Hargs & Hpost)".
      iDestruct "Hpost" as (out after Hrun) "Hnew".
      iExists out, after. iFrame "Hnew". iIntros "Hnew". iFrame "Hp Hargs".
      iExists out, after. iFrame. iPureIntro. split; first done.
      destruct out; [by rewrite Hvector|done].
    - have Hordinary : route w f ≠ VectorCall by rewrite -Hroute.
      iIntros (n Hn).
      rewrite (proj1 (count_inverse (Z.of_nat (positional_count a)) _ ltac:(lia))) in Hn.
      iDestruct (loan_ordinary_frame with "Hargs") as "[Hargs Hrestore]".
      iPoseProof ("Hfallback" $! p (ordinary_frame fr a) f names a w n with
        "[] [] [] [] [] Hp Hargs Hw") as "Hcall"; try done.
      iApply (wp_wand with "Hcall"). iIntros (r) "($ & Hargs & $)".
      by iApply "Hrestore".
  Qed.
End Bridge.
