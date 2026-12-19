From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import DictWalk.
From SnakeEyes.CAPI Require Import Unary Reference DictWalk.
From SnakeEyes.CPython Require Import GCAlloc ReserveCells IndexStrong ArrayCopy
  BoundArguments StackUnpackFrame StackUnpackMask StackUnpackScan.

Local Open Scope Z_scope.

Section Items.
  Context {W Id E : Type} `{!refinedcG Σ}.
  Variable model : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> Id -> iProp Σ.
  Variable live : W -> Id -> Prop.
  Variable address : Id -> loc.
  Local Notation at_w := (λ _ : W, address).

  Definition su_rows w (kws : list (Id * Id)) :=
    (λ kv, KeywordRow (address kv.1) (address kv.2) (is_string model w kv.1)) <$> kws.

  Lemma su_rows_valid w obj sparse :
    positions model w obj = Some sparse ->
    su_valid (su_rows w (live_entries sparse)) = valid_keywords model w obj.
  Proof.
    intros Hs. rewrite /su_valid /su_rows /valid_keywords Hs.
    induction (live_entries sparse) as [|[x y] kws IH]; first done.
    simpl. by rewrite IH.
  Qed.

  (* One temporary type loan per occurrence. Distinct rows are allowed
     to share a type object and the source can contain repeated values. *)
  Definition su_key_loans w (kws : list (Id * Id)) :=
    ([∗ list] kv ∈ kws, runtime w None -∗
        su_key_flag (address kv.1) (is_string model w kv.1) ∗
        (su_key_flag (address kv.1) (is_string model w kv.1) -∗ runtime w None))%I.

  Lemma su_borrow_output b saved w x :
    borrow_output live at_w b (Some saved) w (Some x) -∗
    ⌜live w x ∧ (address x).2 ≠ 0⌝ ∗ pointer_word b (address x).
  Proof.
    iIntros "Hb". iDestruct "Hb" as (v [Hb [Hx [Hv Hnz]]]) "Hb".
    have -> : v = val_of_loc (address x).
    { apply malloc_live_result; first exact Hv. intros H. by rewrite H in Hnz. }
    by iFrame.
  Qed.

  (* Use the ordinary _Py_NewRef contract, once per occurrence. *)
  Lemma su_copy_items e w xs R :
    Forall (λ x, live w x ∧ (address x).2 ≠ 0) xs ->
    retain_item runtime owned live at_w (su_retain e) -∗ runtime w None -∗
    (bc_refs owned address xs -∗ runtime w None -∗ R) -∗
    copy_refs (su_retain e) (address <$> xs) R.
  Proof.
    induction xs as [|x rest IH]; iIntros (Hxs) "#Hretain Hw Hnext".
    - rewrite fmap_nil /= /bc_refs /=. by iApply ("Hnext" with "[] Hw").
    - apply Forall_cons in Hxs as [[Hx Hnz] Hrest].
      rewrite fmap_cons /=. iApply (wp_wand with "(Hretain [] Hw)").
      { by iPureIntro; rewrite /borrowed val_to_of_loc. }
      iIntros (r) "($ & Hx & Hw)".
      iApply (IH Hrest with "Hretain Hw"). iIntros "Hxs Hw".
      iApply ("Hnext" with "[Hx Hxs] Hw").
      rewrite /bc_refs big_sepL_cons. by iFrame.
  Qed.
End Items.
