From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile Packing
  BuildValue BuildFormat ParseArgs ArgumentChoice GroupLifetime.
From SnakeEyes.Iris Require Import Ownership ArgumentList RootList Methods CountedGraph
  GroupState GroupBuilder GroupLifetime GroupEntry.
From SnakeEyes.CAPI Require Import Binary Ternary Binding WithTemporary CString
  AsciiConversion BuildValue ParseArgs HandleTable HandleDrop RootPointer PositionLink PositionCount GroupLink.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof Counted Roundtrip.

Section Eager.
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
  Local Notation result := (verdict policy typ).
  Local Notation fresh := fresh_sequence.
  Implicit Types (w : sequence_world Id) (args : list (ownership * Id)).

  Definition final allow w rs args loans f g s u v :=
    let out := result args.*2 in
    let after := finish policy args.*2 w in
    (⌜eager policy empty none system typ allow args w out after⌝ ∗
     name f s ∗ name g u ∗ roots loans ∗
     ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
     success_refs (testable γ tab) out ∗
     state after (with_return Some (debited rs args) out) (pending out) ∗
     retired_group policy γ w args)%I.

  (* Call sites on the far side of a failing allocation need no
     foreign code. After allocation, arity controls promotion. *)
  Definition group_tail allow items load parse pin drop : iProp Σ :=
    if over_budget policy items then emp%I else
      (fntbl_entry load (selection_body allow pin parse) ∗ reader parse ∗
       pin_when γ tab pin (selected typ items) ∗ disposes γ η tab drop)%I.

  (* The parser consumes the fresh tuple's loan before its owning
     reference is released. The release cannot consume the promoted
     reference or a pending error, even if they alias input words. *)
  Theorem wp_group_guarded allow make load parse pin drop (f g : loc * Qp) s u w rs args loans :
    args ≠ [] -> accepts ExplicitTuple args.*1 s -> covers loans (inputs Retain args) ->
    matches (shape allow) u ->
    writer (length args) make -∗ group_tail allow args.*2 load parse pin drop -∗
    name f s -∗ name g u -∗ roots loans -∗ roots (inputs Transfer args) -∗ state w rs None -∗
    WP build_call make (f,ptr <$> args.*2)
      {{ temporary_steps (λ t, call_pair load t g.1) drop (final allow w rs args loans f g s u) }}.
  Proof.
    iIntros (Hne Hs Hcover Hu) "Hmake Htail Hf Hg Hl Hm Hw".
    iDestruct (facts with "Hw") as %[Hc _].
    have Heager : eager policy empty none system typ allow args w
      (result args.*2) (finish policy args.*2 w) by apply eager_exact.
    iPoseProof (wp_group policy γ η ρ empty none system typ tab make _ w rs args loans
      f s Hne eq_refl Hs Hcover with "Hmake Hf Hw Hl Hm") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hchecked & %Hv & Hf & Hl & H)".
    unfold issued in Hv. iEval (rewrite /received) in "H".
    destruct (over_budget policy args.*2) eqn:Hsize.
    - iDestruct "H" as "[_ Hw]".
      iLeft. iSplit; first done. iIntros (z Hz).
      rewrite /final. iFrame (Heager).
      rewrite /verdict /finish /retired_group Hsize. iFrame "Hf Hg Hl".
      iSplit; first done. iSplit; first done. by iSplitL "Hw".
    - iDestruct "H" as "(_ & %Hsafe & Hw & Hpub & Ht)".
      have Ht : pointer_value v (Some (ptr (fresh w))) by split; [done|apply nonnull].
      iRight. iExists (ptr (fresh w)).
      iSplit; first done. iSplitL "Hchecked"; first by iApply "Hchecked".
      iEval (rewrite /group_tail Hsize) in "Htail".
      iDestruct "Htail" as "(Hload & Hparse & Hpin & Hdrop)".
      have Hitems : args.*2 ≠ [] by destruct args.
      have Hparsed := GroupLifetime.parsed policy system typ allow args.*2 w Hitems.
      iEval (rewrite -Hparsed) in "Hpin".
      iPoseProof (wp_guarded_group γ ρ system typ tab policy η empty none allow load parse pin
        (fresh w) g u (assembled policy args.*2 w) _ Hu
        with "Hload Hparse Hpin Ht Hg Hw") as "H".
      iEval (rewrite Hparsed) in "H".
      iApply (wp_wand with "H"). iIntros (r) "(Ht & Hg & %Hr & Hout & Hw)".
      iSplit; first by iPureIntro; eapply encodes_pointer.
      iPoseProof (wp_dispose policy γ η ρ empty none system typ tab drop v w
        (debited rs args) args Hv Hsafe with "Hdrop Hw Hpub Ht") as "H".
      iApply (wp_wand with "H"). iIntros (_) "[Hw Hd]".
      rewrite /final. iFrame (Heager).
      rewrite /verdict /finish /retired_group Hsize. by iFrame "Hf Hg Hl Hout Hw Hd".
  Qed.

  Theorem wp_group_steps allow make load parse pin drop (f g : loc * Qp) s u w rs args loans :
    args ≠ [] -> accepts ExplicitTuple args.*1 s -> covers loans (inputs Retain args) ->
    matches (shape allow) u ->
    fntbl_entry load (selection_body allow pin parse) -∗
    writer (length args) make -∗ reader parse -∗ promotes γ tab pin -∗ disposes γ η tab drop -∗
    name f s -∗ name g u -∗ roots loans -∗ roots (inputs Transfer args) -∗ state w rs None -∗
    WP build_call make (f,ptr <$> args.*2)
      {{ temporary_steps (λ t, call_pair load t g.1) drop (final allow w rs args loans f g s u) }}.
  Proof.
    iIntros (Hne Hs Hcover Hu) "Hload Hmake Hparse Hpin Hdrop Hf Hg Hl Hm Hw".
    iApply (wp_group_guarded allow make load parse pin drop f g s u w rs args loans
      Hne Hs Hcover Hu with "Hmake [Hload Hparse Hpin Hdrop] Hf Hg Hl Hm Hw").
    unfold group_tail. destruct (over_budget policy args.*2); first done.
    iFrame "Hload Hparse Hdrop". by destruct (selected typ args.*2).
  Qed.

  Theorem wp_eager mode client make load parse pin drop (f g : loc * Qp) s u w rs x :
    accepts ExplicitTuple [mode] s -> matches (shape false) u ->
    fntbl_entry client (impl_client_build_and_hold drop load make) -∗
    fntbl_entry load (impl_client_hold pin parse) -∗
    writer 1%nat make -∗ reader parse -∗ promotes γ tab pin -∗ disposes γ η tab drop -∗
    name f s -∗ name g u -∗ root γ x -∗ state w rs None -∗
    WP call_three client f.1 (ptr x) g.1
      {{ final false w rs [(mode,x)] (inputs Retain [(mode,x)]) f g s u }}.
  Proof.
    iIntros (Hs Hu) "Hfn Hload Hmake Hparse Hpin Hdrop Hf Hg Hx Hw".
    iApply (wp_build_temporary with "Hfn").
    iAssert (roots (inputs Retain [(mode,x)]) ∗ roots (inputs Transfer [(mode,x)]))%I
      with "[Hx]" as "[Hl Hm]"; first by destruct mode; rewrite /list_roots /=; iFrame.
    by iApply (wp_group_steps false make load parse pin drop f g s u w rs [(mode,x)]
      _ ltac:(done) Hs (covers_self _) Hu with "Hload Hmake Hparse Hpin Hdrop Hf Hg Hl Hm Hw").
  Qed.
End Eager.
