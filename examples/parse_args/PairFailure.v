From caesium Require Import proofmode.
From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Construction SequenceStorage BuilderProfile Packing
  BuildValue BuildFormat ParseArgs ArgumentChoice GroupLifetime.
From SnakeEyes.Iris Require Import Ownership ArgumentList RootList Methods CountedGraph
  GroupState GroupBuilder GroupLifetime GroupEntry.
From SnakeEyes.CAPI Require Import Binary Ternary Binding WithTemporary CString
  AsciiConversion BuildValue ParseArgs HandleTable HandleDrop RootPointer PositionLink GroupLink.
From SnakeEyes.Examples.BuildValue Require Import Graph.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof Counted Roundtrip Eager.

Section PairFailure.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation state := (precise policy γ η ρ empty none system typ).
  Local Notation writer := (groups policy γ η ρ empty none system typ tab).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 1%nat).
  Local Notation roots := (list_roots γ).

  Implicit Types (x : Id) (first second : ownership).

  Definition pair first second x := [(first,x);(second,x)].
  Definition once first second x :=
    match first,second with Transfer,Transfer => [] | _,_ => [x] end.

  Lemma repeated first second x :
    covers (once first second x) (inputs Retain (pair first second x)).
  Proof.
    destruct first,second; [apply covers_twice|apply covers_self|apply covers_self|apply covers_self].
  Qed.

  Lemma same_only first second x :
    borrowed γ first second x ⊣⊢ roots (once first second x).
  Proof. destruct first,second; last done; by rewrite /list_roots /= right_id. Qed.

  Lemma same_every first second x :
    transferred γ first second x ⊣⊢ roots (inputs Transfer (pair first second x)).
  Proof. destruct first,second; first done; by rewrite /list_roots /= right_id. Qed.

  Definition extra first second x : gmultiset Id :=
    list_to_set_disj (inputs Transfer (pair first second x)).

  Lemma balanced rs first second x :
    debited (rs ⊎ extra first second x) (pair first second x) = rs.
  Proof. unfold debited, extra. multiset_solver. Qed.

  Definition problem x :=
    if over_budget policy [x;x] then build_fault policy AllocationFailed else typ.

  Lemma rejects x :
    verdict policy typ [x;x] = Raised (problem x).
  Proof. unfold verdict, problem. by destruct (over_budget policy [x;x]). Qed.

  (* Neither stage can return an owned result. Every transferred
     occurrence is consumed even when allocation itself fails. *)
  Theorem wp_pair_guarded first second client make load parse pin drop
      (f g : loc * Qp) s u w rs x :
    accepts ExplicitTuple [first;second] s -> matches (shape true) u ->
    fntbl_entry client (impl_client_build_pair_and_hold drop load make) -∗
    writer 2%nat make -∗
    (if over_budget policy [x;x] then emp else
       fntbl_entry load (impl_client_optional_or_self pin parse) ∗
       reader parse ∗ disposes γ η tab drop) -∗
    name f s -∗ name g u -∗ borrowed γ first second x -∗ transferred γ first second x -∗
    state w (rs ⊎ extra first second x) None -∗
    WP call_three client f.1 (val_of_loc (ptr x)) g.1 {{ v,
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ name f s ∗ name g u ∗ borrowed γ first second x ∗
      state (finish policy [x;x] w) rs (Some (problem x)) ∗
      retired_group policy γ w (pair first second x) }}.
  Proof.
    iIntros (Hs Hu) "Hfn Hmake Htail Hf Hg Hl Hm Hw".
    iEval (rewrite same_only) in "Hl". iEval (rewrite same_every) in "Hm".
    iPoseProof (wp_group_guarded policy γ η ρ empty none system typ tab true make load
      parse pin drop f g s u w _ (pair first second x) _ ltac:(done) Hs
      (repeated _ _ _) Hu with "Hmake [Htail] Hf Hg Hl Hm Hw") as "H".
    { unfold group_tail. change (pair first second x).*2 with [x;x].
      destruct (over_budget policy [x;x]); first done.
      iDestruct "Htail" as "(Hload & Hparse & Hdrop)". by iFrame. }
    iPoseProof (wp_build_steps true client make load drop f.1 (ptr x) g.1
      (final policy γ η ρ empty none system typ tab true w (rs ⊎ extra first second x)
        (pair first second x) (once first second x) f g s u) with "Hfn H") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "(_ & Hf & Hg & Hl & %Hv & _ & Hw & Hd)".
    have Hbad : verdict policy typ (pair first second x).*2 = Raised (problem x)
      by apply rejects.
    rewrite Hbad in Hv. iEval (rewrite Hbad balanced) in "Hw".
    rewrite same_only. by iFrame.
  Qed.

  Theorem wp_pair_failure first second client make load parse pin drop
      (f g : loc * Qp) s u w rs x :
    accepts ExplicitTuple [first;second] s -> matches (shape true) u ->
    fntbl_entry client (impl_client_build_pair_and_hold drop load make) -∗
    fntbl_entry load (impl_client_optional_or_self pin parse) -∗
    writer 2%nat make -∗ reader parse -∗ promotes γ tab pin -∗ disposes γ η tab drop -∗
    name f s -∗ name g u -∗ borrowed γ first second x -∗ transferred γ first second x -∗
    state w (rs ⊎ extra first second x) None -∗
    WP call_three client f.1 (val_of_loc (ptr x)) g.1 {{ v,
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ name f s ∗ name g u ∗ borrowed γ first second x ∗
      state (finish policy [x;x] w) rs (Some (problem x)) ∗
      retired_group policy γ w (pair first second x) }}.
  Proof.
    iIntros (Hs Hu) "Hfn Hload Hmake Hparse _ Hdrop Hf Hg Hl Hm Hw".
    iApply (wp_pair_guarded first second client make load parse pin drop f g s u w rs x
      Hs Hu with "Hfn Hmake [Hload Hparse Hdrop] Hf Hg Hl Hm Hw").
    destruct (over_budget policy [x;x]); by iFrame.
  Qed.
End PairFailure.
