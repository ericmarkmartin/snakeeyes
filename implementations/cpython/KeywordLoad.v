From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import Reference VectorCount.
From SnakeEyes.CPython Require Import CheckCall VectorDictFrame
  KeywordProtocol KeywordArray KeywordRelease.

Local Open Scope Z_scope.

Section Load.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.

  Local Notation dispose := (kw_dispose runtime receiver address release dict).
  Local Notation callback := (kw_callback m runtime receiver owned address).
  Variable prepare : effect W (expanded_args Id) E.

  (* The packer is given the source pointers and a snapshot of both
     argument lists. On success the callback sees that same order.
     On failure no extra resources escape the helper. R restores the
     caller's source loans on either exit. *)
  Definition kw_load t src k v xs kws w (R : iProp Σ) :=
    (∀ slot, ⌜has_layout_loc slot void*⌝ -∗ slot ↦|void*| -∗
      WP kw_unpack_call dict t src v k slot {{ ret, R ∗ (
        (∃ err mid, ⌜ret = val_of_loc NULL_loc ∧ prepare w (Raised err) mid⌝ ∗
          slot ↦|void*| ∗ runtime mid (Some err)) ∨
        (∃ array names q bytes key mid,
          let arg := (key, VectorArgs xs kws) in
          ⌜ret = val_of_loc array ∧ prepare w (Returned arg) mid ∧
            expanded_ready m mid arg ∧ (q ≤ 1)%Qp⌝ ∗
          loc_in_bounds array 0 ∗ slot ↦ val_of_loc names ∗
          kw_array receiver address array names q bytes arg ∗
          dispose array names q bytes arg v ∗ runtime mid None)) }})%I.

  (* The pointer was selected before argument preparation. Require its
     contract in the world where it runs. This neither repeats dispatch
     nor assumes that the callable still has the same vector slot. *)
  Definition kw_saved fn p f xs kws w :=
    (∀ array names q bytes key mid,
      let arg := (key, VectorArgs xs kws) in
      ⌜prepare w (Returned arg) mid⌝ -∗ ⌜expanded_ready m mid arg⌝ -∗ ⌜(q ≤ 1)%Qp⌝ -∗
      callback fn p f mid arg array names q bytes)%I.

  Lemma kw_load_apply check t fn p f src k v xs kws w R (Φ : val -> iProp Σ) :
    check_spec runtime owned t check -∗ kw_saved fn p f xs kws w -∗
    receiver p f -∗ kw_load t src k v xs kws w R -∗
    (∀ ret, R -∗ receiver p f -∗
      object_post runtime owned (expanded_call prepare (expanded_vector m f) release w) ret -∗ Φ ret) -∗
    kw_unpack dict check t (fn_loc fn) p src k v (length xs) Φ.
  Proof.
    iIntros "#Hcheck Hsaved Hp Hload Hnext". iIntros (slot Hslot) "Hslot".
    iApply (wp_wand with "(Hload [] Hslot)"); first done.
    iIntros (ret) "[HR [Hfail|Hsuccess]]".
    - iDestruct "Hfail" as (err mid [-> Hfail]) "[Hslot Hw]".
      iLeft. iFrame "Hslot". iSplit; first done. iApply ("Hnext" with "HR Hp").
      iExists (Raised err), mid. iSplit.
      + by iPureIntro; apply expanded_failure.
      + iFrame. iPureIntro. apply val_to_of_loc.
    - iDestruct "Hsuccess" as (array names q bytes key mid (-> & Hprep & Hready & Hq))
        "(Hb & Hslot & Harray & Hfree & Hw)".
      iRight. iExists array, names. iFrame "Hb Hslot". iSplit; first done.
      iPoseProof ("Hsaved" $! array names q bytes key mid with "[//] [//] [//]") as "Hcall".
      iApply (kw_apply m runtime receiver owned address release dict prepare check t fn p f
        array names q bytes (key,VectorArgs xs kws) v _ w mid _ Hprep eq_refl
        with "Hcheck Hcall Hfree Hp Harray Hw").
      iIntros (r) "Hp Hpost". by iApply ("Hnext" with "HR Hp Hpost").
  Qed.
End Load.
