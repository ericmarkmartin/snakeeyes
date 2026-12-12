From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length.

From SnakeEyes.CAPI Require Import Unary.

Section Size.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable lookup : World -> Object -> option Slot.
  Variable missing_error : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  (* The binding supplies evidence that this pointer denotes a live object. *)
  Variable receiver : loc -> Object -> iProp Σ.

  Definition size_post p o w v : iProp Σ :=
    (∃ r err after, ⌜val_to_Z v ssize_t = Some r⌝ ∗
       ⌜size_call (max_int ssize_t) lookup missing_error invoke o w r err after⌝ ∗
       receiver p o ∗ runtime after err)%I.

  Definition size_spec (size : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
        WP call_ptr size p {{ size_post p o w }})%I.

  Lemma wp_size_result size p o w :
    size_spec size -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr size p {{ v, ∃ r err after,
      ⌜val_to_Z v ssize_t = Some r⌝ ∗
      ⌜(0 <= r <= max_int ssize_t /\ err = None) \/
        (r = -1 /\ exists e, err = Some e)⌝ ∗ receiver p o ∗ runtime after err }}.
  Proof.
    iIntros "#Hapi Hp Hw".
    iPoseProof ("Hapi" with "Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (r err after Hr Hcall) "[Hp Hw]".
    iExists r, err, after. iFrame. iSplit; first done.
    iPureIntro. eapply size_result. exact Hcall.
  Qed.

  Lemma wp_size_known_length size p o w s n :
    lookup w o = Some s ->
    (forall out after, invoke s o w out after ->
       out = Returned n /\ after = w) ->
    size_spec size -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr size p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗ receiver p o ∗ runtime w None }}.
  Proof.
    iIntros (Hslot Hlength) "#Hapi Hp Hw".
    iPoseProof ("Hapi" with "Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (r err after Hr Hcall) "[Hp Hruntime]".
    destruct (size_known_length _ lookup missing_error invoke o w s n r err after
                Hslot Hlength Hcall)
      as (-> & -> & ->). by iFrame.
  Qed.
End Size.
