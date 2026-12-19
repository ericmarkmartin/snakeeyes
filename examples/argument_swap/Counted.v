From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects ExceptionFields CacheProgram
  ContextEdge ContextActions ContextCases ArgsFinalizer ArgumentSwap ArgumentOrder.
From SnakeEyes.Iris Require Import Ownership Collection RegisteredHeap.
Require SnakeEyes.Iris.ContextEdge SnakeEyes.Iris.ArgumentServices SnakeEyes.Iris.ArgumentOrder.
From SnakeEyes.CAPI Require Import Unary Binary Reference HandleTable Binding ExceptionFields.
Require SnakeEyes.CAPI.ExceptionSlot.
From SnakeEyes.Examples.ArgumentSwap Require Import Proof.

Section Counted.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable tab : table nat.
  Variable machine : object_heap nat -> frame nat -> gmultiset nat -> iProp Σ.
  Variable physical_ref : nat -> iProp Σ.
  Local Notation ptr := (address tab).
  Local Notation owned := (ExceptionSlot.owned γ tab physical_ref).
  Local Notation ref x := (owned (ptr x) x).
  Local Notation recv := (ref src).
  Local Notation input := (ref target).

  Definition state b :=
    (Iris.ArgumentOrder.state γ η b ∗ machine (image b) (status b) (handles b))%I.
  Definition output x v := (⌜v = val_of_loc (ptr x)⌝ ∗ ref x)%I.

  Definition read api b :=
    (recv -∗ state b -∗ WP call_ptr api (ptr src) {{ v,recv ∗
      optional_ref owned (Some (item b)) v ∗ state (copy b) }})%I.

  (* The getter retained old, so dropping its field occurrence inside
     the setter preserves the committed state in this profile. *)
  Definition write api twice :=
    (recv -∗ input -∗ state (held twice) -∗
      WP call_pair api (ptr src) (ptr target) {{ _,recv ∗ input ∗ state (written twice) }})%I.

  Definition release api twice order :=
    (ref old -∗ state (awaiting twice order) -∗
      WP call_ptr api (ptr old) {{ _,retired γ old ∗ state (unwound order) }})%I.

  Definition local_machine s w roots (_ : option nat) :=
    machine (heap s (slot w)) w roots.

  (* The ordinary counted exception getter suffices at all three
     possible read sites. Keep the other record permissions separate. *)
  Lemma focus b :
    state b ⊣⊢
      ExceptionSlot.state γ η (location b) fields Args (local_machine (location b))
        (status b) (handles b) None ∗ Iris.ContextEdge.remainder γ (location b).
  Proof.
    rewrite /state /Iris.ArgumentOrder.state /image RegisteredHeap.focus.
    rewrite /ExceptionSlot.state. iSplit; iIntros "[[Hw Hr] Hm]"; by iFrame.
  Qed.

  Lemma lift_read api b :
    owner (location b) = src ->
    ExceptionSlot.reading γ η (location b) fields Args tab (local_machine (location b))
      physical_ref api (status b) (handles b) None -∗ read api b.
  Proof.
    intros Ho. rewrite /ExceptionSlot.reading Ho /read (focus b).
    iIntros "Hread Hr [Hw Hrest]".
    iApply (wp_wand with "(Hread Hr Hw)"). iIntros (v) "(Hr & Hv & Hw)".
    iSplitL "Hr"; first done. iSplitL "Hv"; first done. iApply (focus (copy b)). iSplitL "Hw"; done.
  Qed.

  Definition valid v := is_Some (val_to_loc v).
  Definition put_entry api := projected_binding (Σ:=Σ) (pair_call api) (λ _,tt).
  Definition drop_entry (api : loc) :=
    projected_binding (Σ:=Σ) (λ v, Call (Val api) [Val v]) (λ _,tt).

  Lemma read_service get b :
    read get b -∗ Iris.ArgumentServices.read (ptr src) valid recv output state (getter_entry get) b.
  Proof.
    iIntros "Hread Hr Hw". iApply (wp_wand with "(Hread Hr Hw)").
    iIntros (v) "(Hr & Hv & Hw)". iDestruct "Hv" as (p [Hp Hnz]) "[-> Hx]".
    iSplit; first by iPureIntro; exists (ptr (item b)).
    destruct (val_of_to_loc _ _ Hp) as [->|[_ Hz]]; last by rewrite Hz in Hnz.
    rewrite /output. by iFrame.
  Qed.

  Lemma release_service drop twice order :
    release drop twice order -∗
    Iris.ArgumentServices.release output state (retired γ old) (drop_entry drop) twice order.
  Proof.
    iIntros "Hdrop" (v) "[-> Hx] Hw". by iApply ("Hdrop" with "Hx Hw").
  Qed.

  Theorem wp_order order twice client get set drop :
    fntbl_entry client (implementation order get set drop) -∗
    read get (initial twice) -∗ write set twice -∗
    read get (reading twice order) -∗ release drop twice order -∗
    recv -∗ input -∗ state (initial twice) -∗
    WP call_pair client (ptr src) (ptr target) {{ v,
      recv ∗ input ∗ output (answer order) v ∗ retired γ old ∗ state (issued order) }}.
  Proof.
    iIntros "Hclient Hfirst Hset Hsecond Hdrop Hr Ht Hw".
    iApply (wp_body with "Hclient").
    iApply (Iris.ArgumentServices.execute (ptr src) (ptr target) valid
      recv input output state (retired γ old) (getter_entry get) (put_entry set)
      (drop_entry drop) twice order with "[Hfirst] Hset [Hsecond] [Hdrop] Hr Ht Hw").
    - by iApply (read_service with "Hfirst").
    - by iApply (read_service with "Hsecond").
    - by iApply (release_service with "Hdrop").
  Qed.
End Counted.
