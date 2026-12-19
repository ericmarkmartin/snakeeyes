From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import DictWalk.
From SnakeEyes.CAPI Require Import Unary Reference Ssize DictWalk.
From SnakeEyes.CPython Require Import ReserveCells IndexStrong ArrayCopy BoundArguments
  StackUnpackFrame StackUnpackMask StackUnpackScan StackUnpackItems.

Local Open Scope Z_scope.

Section Cursor.
  Context {W Id E : Type} `{!refinedcG Σ}.
  Variable model : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Variable address : Id -> loc.
  Local Notation at_w := (λ _ : W, address).

  (* The number of key/value pairs controls the induction. The C cursor
     is allowed to skip an arbitrary number of holes on each step. *)
  Theorem su_cursor e k obj w sparse i kws R :
    positions model w obj = Some sparse ->
    Z.of_nat (length sparse) ≤ max_int ssize_t ->
    0 ≤ i -> remaining sparse i = kws ->
    dict_next_spec model runtime receiver live at_w (su_next e) -∗
    retain_item runtime owned live at_w (su_retain e) -∗
    su_key_loans model runtime address w kws -∗
    receiver k obj -∗ runtime w None -∗
    (bc_refs owned address (fst <$> kws) -∗ bc_refs owned address (snd <$> kws) -∗
      receiver k obj -∗ runtime w None ==∗ R) -∗
    su_scan e k (su_rows model address w kws) i R.
  Proof.
    intros Hs Hbound. revert i.
    induction kws as [kws IH] using
      (well_founded_induction (well_founded_ltof _ (@length (Id * Id)))).
    iIntros (i Hi Hrest) "#Hnext #Hretain Hloans Hk Hw Hdone".
    have Hprogress := next_progress sparse i Hi.
    destruct (dict_next sparse i) as [[j [x y]]|] eqn:Hstep;
      [destruct Hprogress as [[Hj _] Htail]; rewrite Htail in Hrest
      |rewrite Hprogress in Hrest]; subst kws;
      iIntros (a b c) "Ha Hb Hc";
      iDestruct "Hb" as (vb Hvb Hb) "Hb";
      iDestruct "Hc" as (vc Hvc Hc) "Hc";
      iPoseProof ("Hnext" $! k a b c (Some vb) (Some vc) obj w None sparse i
        with "[//] [//] Hk Hw Ha [$Hb] [$Hc]") as "Hcall"; try done.
    all: iApply wp_fupd; iApply (wp_wand with "Hcall"); iIntros (v) "Hpost";
      iDestruct "Hpost" as (found Hv) "(Hk & Hw & Hpos)";
      iEval (rewrite Hstep) in "Hpos".
    - iDestruct "Hpos" as "(-> & Ha & Hb & Hc)".
      iDestruct (su_borrow_output with "Hb") as "[%Hx Hb]".
      iDestruct (su_borrow_output with "Hc") as "[%Hy Hc]".
      iModIntro. iExists j. iFrame "Ha Hb Hc". iSplit; first done.
      iDestruct "Hloans" as "[Hloan Hloans]".
      iDestruct ("Hloan" with "Hw") as "[$ Hback]". iIntros "Hflag".
      iApply (su_copy_items runtime owned live address e w [x;y]
        with "Hretain (Hback Hflag)").
      { constructor; first exact Hx. constructor; first exact Hy. constructor. }
      iIntros "(Hx & Hy & _) Hw".
      iApply (IH (remaining sparse j) ltac:(rewrite /ltof length_cons; lia) j
        ltac:(lia) eq_refl with "Hnext Hretain Hloans Hk Hw").
      iIntros "Hxs Hys Hk Hw".
      by iApply ("Hdone" with "[$Hx $Hxs] [$Hy $Hys] Hk Hw").
    - iDestruct "Hpos" as "(-> & Ha & [_ Hb] & [_ Hc])".
      iEval (rewrite !fmap_nil /bc_refs /=) in "Hdone".
      iMod ("Hdone" with "[] [] Hk Hw") as "HR"; try done.
      iModIntro. iFrame "Ha HR". iSplit; first done.
      iSplitL "Hb"; [iExists vb|iExists vc]; by iFrame.
  Qed.
End Cursor.
