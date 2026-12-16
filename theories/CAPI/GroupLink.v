From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed SequenceStorage
  BuilderProfile Packing BuildValue BuildFormat BuildTags GroupLifetime.
From SnakeEyes.Iris Require Import Contract Ownership ArgumentList RootList LoanList
  Publication Realization RealizeEffects BuildTags CountedGraph GroupState GroupBuilder
  GroupLifetime GroupEntry.
From SnakeEyes.CAPI Require Import CString BuildValue HandleTable RootPointer
  CheckedHandle BuildWords.

Section Inputs.
  Context {Id V : Type} {Σ : gFunctors}.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation reader := (checked_read (Σ:=Σ) tab).
  Variable worker : binding Σ (grouping * list (ownership * Id)) V.

  Lemma mapped_inputs xs Φ :
    run_each reader (ptr <$> xs) Φ ⊣⊢ Φ xs.
  Proof.
    revert Φ. induction xs as [|x xs IH]; intros Φ; first done.
    change ((⌜ptr x = ptr (HandleTable.decode tab (ptr x))⌝ ∗
       run_each reader (ptr <$> xs) (λ ys, Φ (HandleTable.decode tab (ptr x)::ys)))%I
      ⊣⊢ Φ (x::xs)).
    rewrite inverse IH. iSplit; [by iIntros "[_ $]"|by iIntros "$"].
  Qed.

  (* This is an equality of runs on represented inputs. A borrowed
     reference may justify several identical pointer words. *)
  Lemma tagged_inputs how args s Φ :
    accepts how args.*1 s ->
    run (BuildTags.decode reader worker) (s,ptr <$> args.*2) Φ ⊣⊢ run worker (how,args) Φ.
  Proof.
    intros Hs. rewrite /BuildTags.decode /= (proj2 (parse_exact _ _ _) Hs).
    have Hpair : combine args.*1 args.*2 = args.
    { clear Hs. induction args as [|[tag x] rest IH]; first done.
      exact (f_equal (cons (tag,x)) IH). }
    rewrite !length_fmap mapped_inputs Hpair.
    iSplit; [by iIntros "[_ $]"|by iIntros "$"].
  Qed.
End Inputs.

Section Link.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation state := (precise policy γ η ρ empty none system typ).
  Local Notation service := (entry policy γ η ρ empty none system typ).
  Local Notation worker := (publish_binding service (publish_pointer tab)).
  Local Notation roots := (list_roots γ).
  Local Notation post := (received policy γ η ρ empty none system typ).
  Local Notation t := fresh_sequence.

  Definition raw := BuildTags.decode (checked_read tab) worker.
  Definition groups n fn := returns_words (direct n) (build_call fn) raw checked.

  Theorem realize_raw : realizable raw.
  Proof.
    apply realize_decode; first apply realize_checked.
    apply realize_publication; [apply GroupEntry.realize_entry|apply realize_publish].
  Qed.

  Theorem wp_group fn n w rs args loans (f : loc * Qp) s :
    args ≠ [] -> length args = n -> accepts ExplicitTuple args.*1 s ->
    covers loans (inputs Retain args) ->
    groups n fn -∗ cstring_fraction f.1 f.2 s -∗ state w rs None -∗
    roots loans -∗ roots (inputs Transfer args) -∗
    WP build_call fn (f, ptr <$> args.*2) {{ v,
      checked v ∗ ⌜val_to_loc v = Some (outcome_pointer tab (issued policy w args))⌝ ∗
      cstring_fraction f.1 f.2 s ∗ roots loans ∗ post w rs args }}.
  Proof.
    iIntros (Hne Hn Hs Hcover) "#Hfn Hf Hw Hl Hm".
    iApply ("Hfn" $! f s (ptr <$> args.*2) (ptr <$> args.*2) _ with "Hf []").
    { iPureIntro. split; first done. by rewrite !length_fmap. }
    rewrite /raw (tagged_inputs tab worker ExplicitTuple args s _ Hs).
    iPoseProof (invoke policy γ η ρ empty none system typ w rs args loans Hne Hcover
      with "Hw Hl Hm") as "H".
    iApply (run_wand service with "H"). iIntros (out) "(-> & Hl & Hpost)".
    iIntros "Hf _". iFrame "Hf Hl Hpost". iPureIntro. apply val_to_of_loc.
  Qed.

  (* A release link specialized to immediately reclaimed temporaries.
     Reading the old object through a dangling pointer is never needed. *)
  Definition disposes (fn : loc) : iProp Σ :=
    (□ ∀ v x Φ, ⌜val_to_loc v = Some (ptr x)⌝ -∗
      run (dispose γ η) x Φ -∗ WP Call (Val fn) [Val v] {{ _, Φ tt }})%I.

  Lemma wp_dispose fn v w rs args :
    val_to_loc v = Some (ptr (t w)) -> disposable policy typ w rs args ->
    let out := selected typ args.*2 in
    disposes fn -∗
    state (assembled policy args.*2 w) (with_return Some (rs ⊎ {[+ t w +]}) out) (pending out) -∗
    complete policy γ η w args -∗ root γ (t w) -∗
    WP Call (Val fn) [Val v] {{ _,
      state (released w) (with_return Some rs out) (pending out) ∗ retired γ (t w) }}.
  Proof.
    iIntros (Hv Hsafe out) "#Hfn Hw Hp Ht".
    iPoseProof (run_dispose policy γ η ρ empty none system typ w rs args Hsafe
      with "Hw Hp Ht") as "H".
    by iApply ("Hfn" $! v (t w) _ with "[//] H").
  Qed.
End Link.
