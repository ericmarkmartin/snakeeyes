From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile
  BuildValue BuildFormat ObjectBuild.
From SnakeEyes.Iris Require Import Contract Ownership ArgumentList Methods BuildValue
  BuildTags BuildParse.
From SnakeEyes.CAPI Require Import Binary Reference CString BuildValue HandleTable
  CheckedHandle RootPointer BuildWords ObjectBuild.

Section Tested.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Variable tab : table Id.
  Local Notation state := (shared policy γ η ρ empty none system typ).
  Local Notation hold := (root γ).
  Local Notation owns := (at_pointer tab hold).
  Local Notation ptr := (address tab).
  Local Notation worker :=
    (raw policy γ η ρ empty none (checked_read tab) (publish_pointer tab)).

  Definition tests n fn := returns_words (direct n) (build_call fn) worker checked.

  Lemma as_builds n fn :
    tests n fn -∗ builds policy γ η ρ empty none tab n fn.
  Proof. iApply forget_return. Qed.

  Local Notation actual := (λ (mode : ownership) x, [(mode,(ptr x,x))]).
  Local Notation refs := (λ mode keep x,
    borrowed_list (live owns) (inputs keep (actual mode x))).

  Lemma supply mode x :
    hold x ⊣⊢ refs mode Retain x ∗ refs mode Transfer x.
  Proof.
    destruct mode; rewrite /borrowed_list /= !right_id; by rewrite ?left_id live_pointer.
  Qed.

  Lemma retain mode x :
    refs mode Retain x ⊣⊢ remaining γ mode x.
  Proof.
    destruct mode; last done. rewrite /borrowed_list /= right_id. by rewrite live_pointer.
  Qed.

  (* A single argument always takes one input root. Returning that
     root to the caller is specific to non-stealing formats. *)
  Theorem wp_one how mode fn x w (f : loc * Qp) s :
    accepts how [mode] s ->
    let r := prediction policy empty none how [(mode,x)] w in
    tests 1%nat fn -∗ cstring_fraction f.1 f.2 s -∗ hold x -∗ state w None -∗
    WP call_pair fn f.1 (ptr x) {{ v,
      checked v ∗ ⌜val_to_loc v = Some (outcome_pointer tab r.1)⌝ ∗
      cstring_fraction f.1 f.2 s ∗ remaining γ mode x ∗
      success_refs hold r.1 ∗ state r.2 (pending r.1) }}.
  Proof.
    iIntros (Hs r) "Hfn Hf Hx [Hw Htyp]".
    iDestruct (supply mode x with "Hx") as "[Hl Hm]".
    iPoseProof (wp_returning policy γ η ρ empty none system tab checked
      (direct 1%nat) (build_call fn) f s [ptr x] how (actual mode x) _ w Hs
      (covers_self _) with "Hfn Hf [] Hl Hm Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hc & Hv & Hf & _ & Hl & Hr & Hw)".
    iEval (rewrite retain) in "Hl". by iFrame.
  Qed.
End Tested.
