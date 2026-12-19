From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects ContextEdge ExceptionFields ArgumentSwap RetainedSwap.
From SnakeEyes.Iris Require Import Ownership.
Require SnakeEyes.Iris.RetainedSwap.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding HandleTable ExceptionFields.
Require SnakeEyes.CAPI.ExceptionSlot SnakeEyes.CAPI.ArgsSlot.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof.

Section Counted.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable physical : W -> gmultiset Id -> option Id -> iProp Σ.
  Variable physical_ref : Id -> iProp Σ.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab).
  Local Notation owned := (ExceptionSlot.owned γ tab physical_ref).
  Local Notation ref x := (owned (ptr x) x).
  Local Notation recv := (ref src).
  Local Notation item w := (args m w src).
  Local Notation current w := (heap site (Some (item w))).
  Local Notation state := (ExceptionSlot.state γ η site m Args physical).
  Local Notation read := (ExceptionSlot.reading γ η site m Args tab physical physical_ref).
  Local Notation writer := (ArgsSlot.writing γ η site m tab physical physical_ref).
  Local Notation valid := (λ v,is_Some (val_to_loc v)).
  Local Notation store err := (λ w rs,state w rs err).
  Local Notation result := (λ x,optional_ref owned (Some x)).

  (* A one-call setter obligation. In this non-finalizing profile its
     publication is the state handed back to the C caller. *)
  Definition write api w t rs err y :=
    (recv -∗ ref y -∗ state w rs err -∗ WP call_pair api (ptr src) (ptr y) {{ _,
      recv ∗ ref y ∗ state t rs err }})%I.

  Lemma exact_write api w t rs err y :
    (∀ u,replace m Args src (Some y) w err u -> u = t) ->
    writer api w rs err y -∗ write api w t rs err y.
  Proof.
    iIntros (Hknown) "Hset Hp Hy Hw".
    iApply (wp_wand with "(Hset Hp Hy Hw)"). iIntros (_) "($ & $ & H)".
    iDestruct "H" as (u Hu) "Hw". by rewrite (Hknown _ Hu).
  Qed.

  Definition release api w rs err x :=
    (⌜kept (current w) rs err x⌝ -∗ ref x -∗ state w (save rs x) err -∗
      WP call_ptr api (ptr x) {{ _,state w rs err }})%I.

  Lemma read_service get w rs err :
    read get w rs err -∗
      Iris.RetainedSwap.read (ptr src) valid recv result (store err) (getter_entry get)
        w rs (item w).
  Proof.
    iIntros "Hget Hp Hw". iApply (wp_wand with "(Hget Hp Hw)").
    iIntros (v) "(Hp & Hv & Hw)". iSplit.
    - iDestruct "Hv" as (p [Hp _]) "_". by iPureIntro; exists p.
    - iFrame "Hp". by iSplitL "Hv".
  Qed.

  Lemma release_service (drop : loc) w rs err x :
    kept (current w) rs err x ->
    release drop w rs err x -∗
      Iris.RetainedSwap.release result (store err) emp
        (projected_binding (λ v, Call (Val drop) [Val v]) (λ _,tt)) w rs x.
  Proof.
    intros Hguard. iIntros "Hdrop" (v) "Hv Hw".
    iDestruct "Hv" as (p [Hp Hnz]) "[-> Hx]".
    destruct (val_of_to_loc _ _ Hp) as [->|[_ Hz]]; last by rewrite Hz in Hnz.
    iApply (wp_wand with "(Hdrop [//] [Hx] Hw)"); first by iFrame.
    by iIntros (_) "$".
  Qed.

  Theorem wp_retained order client get set drop w t rs err y :
    commit m Args src (Some y) w t ->
    release_field m err (item w) t t ->
    kept (current t) rs err (item w) ->
    fntbl_entry client (implementation order get set drop) -∗
    read get w rs err -∗ write set w t (save rs (item w)) err y -∗
    read get t (earlier order rs (item w)) err -∗
    release drop t (earlier order rs y) err (item w) -∗
    recv -∗ ref y -∗ state w rs err -∗
    WP call_pair client (ptr src) (ptr y) {{ v,recv ∗ ref y ∗ result y v ∗
      ⌜swap m (λ _ _ a b,b = a) order src y w err y t⌝ ∗ state t (save rs y) err }}.
  Proof.
    iIntros (Hset Hquiet Hkept) "Hfn Hsave Hset Hread Hdrop Hp Hy Hw".
    have Hslot : Some (item t) = Some y := proj1 (proj2 Hset).
    have Heq : item t = y by injection Hslot.
    iPoseProof (Iris.RetainedSwap.execute (ptr src) (ptr y) valid recv (ref y)
      result (store err) emp (getter_entry get)
      (projected_binding (pair_call set) (λ _,tt))
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _,tt))
      order w t rs (item w) y with "[Hsave] Hset [Hread] [Hdrop] Hp Hy Hw") as "H".
    - by iApply (read_service with "Hsave").
    - iPoseProof (read_service with "Hread") as "H". by iEval (rewrite Heq) in "H".
    - iApply (release_service with "Hdrop"). by apply framed.
    - iPoseProof (wp_body order client get set drop (ptr src) (ptr y)
        (λ v,(recv ∗ ref y ∗ result y v ∗ emp ∗ state t (save rs y) err)%I)
        with "Hfn H") as "H".
      iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & _ & $)".
      iPureIntro. by apply observation.
  Qed.

  (* With the same tuple installed again, the field edge itself
     prevents the explicit decrement from being a last release. *)
  Corollary wp_same order client get set drop w t rs err :
    commit m Args src (Some (item w)) w t ->
    release_field m err (item w) t t ->
    fntbl_entry client (implementation order get set drop) -∗
    read get w rs err -∗ write set w t (save rs (item w)) err (item w) -∗
    read get t (earlier order rs (item w)) err -∗
    release drop t (earlier order rs (item w)) err (item w) -∗
    recv -∗ ref (item w) -∗ state w rs err -∗
    WP call_pair client (ptr src) (ptr (item w)) {{ v,
      recv ∗ ref (item w) ∗ result (item w) v ∗
      ⌜swap m (λ _ _ a b,b = a) order src (item w) w err (item w) t⌝ ∗
      state t (save rs (item w)) err }}.
  Proof.
    intros Hcommit Hquiet. apply wp_retained; [done|done|].
    have Hslot : Some (item t) = Some (item w) := proj1 (proj2 Hcommit).
    rewrite Hslot. apply installed.
  Qed.
End Counted.
