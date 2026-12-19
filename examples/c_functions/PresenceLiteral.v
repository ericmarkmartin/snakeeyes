From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Constants BuiltinHasattr.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Unary Reference Constants.
From SnakeEyes.CPython Require Import ConstantCode ConstantTable Constant ConstantCounts.
From SnakeEyes.Palladium Require Import ExpressionOwnership.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients.

(* Observe the actual address before hiding the C return value.
   The initialized table pins each saturated count. The client gets
   a fresh logical root for the selected live singleton, even when
   other occurrences of it belong to the suspended caller. *)
Module PresenceLiteral.
  Section Table.
    Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
    Variable constants : constant_model W Id Id.
    Variable heap : W -> object_heap Id.
    Variable ptr : Id -> loc.
    Variable table : loc.
    Local Notation initialized := (initialized_table constants ptr table).
    Local Notation stable := (λ (_ : W) (_ : option Id), initialized).
    Local Notation boolean := (BuiltinPresence.boolean constants).

    Lemma view :
      constant_lifetime constants heap ->
      ⊢ constant_view constants stable (resident heap) (λ _, ptr) table.
    Proof.
      intros Hlive. iIntros "!>" (n c w err Hc) "Htable".
      have Hn : 0 <= n by destruct n; try lia; discriminate.
      rewrite constant_lookup in Hc; last done.
      iDestruct (constant_nonnull constants ptr table c with "Htable") as %Hnz.
      iDestruct "Htable" as "[#Hbounds Htable]".
      iDestruct (big_sepL_lookup_acc (initialized_entry constants ptr table) _ _ _ Hc
        with "Htable") as "[[Hslot Hsat] Hclose]".
      rewrite Z2Nat.id; last done. iExists (ptr (constant_object constants c)).
      iFrame "Hbounds Hslot". iSplit.
      { iPureIntro. intros later. split; first by apply Hlive.
        by rewrite val_to_of_loc. }
      iIntros "Hslot". iApply "Hclose".
      rewrite /initialized_entry Z2Nat.id; last done. by iFrame.
    Qed.

    Variable γ : object_names.
    Variable policy : root_policy Σ W Id.
    Local Notation frame := (protected_frame γ heap policy).

    Theorem read get api filename bad b held w :
      constant_lifetime constants heap ->
      fntbl_entry get (impl_client_constant api) -∗
      fntbl_entry api (impl_Py_GetConstant table filename bad) -∗
      initialized -∗ frame held w None -∗
      WP Call (Val get) [Val (CPresence.boolean_index b)] {{ v,
        ⌜val_to_loc v = Some (ptr (boolean b)) ∧ (ptr (boolean b)).2 ≠ 0⌝ ∗
        initialized ∗ frame (boolean b :: held) w None }}.
    Proof.
      intros Hlife. iIntros "Hget Hapi Htable Hframe".
      pose n := if b then 2%Z else 1%Z.
      pose c := if b then CTrue else CFalse.
      have Hv : val_to_Z (CPresence.boolean_index b) u32 = Some n by destruct b.
      have Hc : constant_of_id n = Some c by destruct b.
      have Heq : constant_object constants c = boolean b by destruct b.
      iApply (wp_forward_scalar u32 get api _ n with "Hget"); first done.
      iApply wp_fupd.
      iPoseProof (wp_valid_constant constants stable (λ _ _, True%I) (resident heap)
        (λ _, ptr) BorrowConstant api table filename bad _ n c w None Hv Hc with
        "Hapi [] [] Htable") as "Hread".
      - by iApply view.
      - iApply grant_borrowed.
      - iApply (wp_wand with "Hread"). iIntros (v) "Hr".
        iEval (rewrite /constant_post Hc Heq) in "Hr".
        iDestruct "Hr" as "(%Hborrow & _ & Htable)".
        have [Hlive Hptr] := Hborrow w.
        iMod (acquire_temporaries γ heap policy [boolean b] held w None
          with "Hframe") as "Hframe"; first by constructor.
        iModIntro. iFrame. done.
    Qed.
  End Table.
End PresenceLiteral.
