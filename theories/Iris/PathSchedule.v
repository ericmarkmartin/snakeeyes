From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph ParseUnits PathConversion
  PathGraph PathTuple PathCases PathSchedule.
From SnakeEyes.Iris Require Import Contract Ownership GraphBootstrap GraphEdit EditIndicator
  RootList ParseUnits ParseConverters PathSlot PathCell PathCases PathTuple PathScenario.

Definition calls p q r a b c : list dest :=
  [(BytesPath,p,a);(TextPath,q,b);(TextPath,r,c)].

Section Parse.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ (option nat)}.
  Local Notation state := (λ γ η, edit_state γ heap η).
  Local Notation held := (λ γ s, receive γ (Some (input s)) (input s)).

  Definition post γ η s k p q r a b c :=
    (held γ s ∗ slots (slot γ η) directions (calls p q r a b c)
        (outputs (result s k)) ∗
      state γ η (final s k) (pending (outcome (result s k))))%I.

  Lemma run_case γ η s k p q r a b c :
    held γ s -∗ cell p a -∗ cell q b -∗ cell r c -∗ state γ η (start k) None -∗
    run (invoke γ η) (Some (input s), format s, calls p q r a b c)
      (λ out, ⌜out = result s k⌝ ∗ post γ η s k p q r a b c).
  Proof.
    iIntros "Hi Hp Hq Hr Hw".
    iPoseProof (run_triple (state γ η) (receive γ) None cell (own (root γ) pointer)
      cleared (PathCases.convert γ η) name (invoke γ η) (Some (input s)) (format s)
      BytesPath TextPath p q r a b c s k with "[] Hi [] [] [] Hp Hq Hr Hw") as "H".
    { iApply paths_ok. }
    { iPureIntro. reflexivity. }
    { iApply callback_ok. }
    { iApply callback_ok. }
    iApply (run_wand with "H"). iIntros (out) "($ & Hi & _ & Hs & Hw)".
    rewrite /post. by iFrame.
  Qed.

  Local Lemma supplied s k :
    Forall (live (heap (start k))) (input s :: children (input s)).
  Proof.
    destruct s; repeat first [apply Forall_cons; split | apply Forall_nil; exact I |
      apply constant_live, list_elem_of_In; vm_compute; repeat first [left; reflexivity | right]].
  Qed.

  Theorem realize_case s k a b c :
    ⊢ |==> ∃ γ η p q r, post γ η s k p q r a b c.
  Proof.
    iMod (bootstrap_graph (heap (start k)) ∅ (closed _)) as (γ) "([Hs Hfacts] & _)".
    { intros x. by rewrite gmultiset_elem_of_empty. }
    iMod (acquire_list_roots _ _ _ _ (supplied s k) with "Hs") as "[Hs Hi]".
    iEval (rewrite list_roots_cons) in "Hi". iDestruct "Hi" as "[Ht Hitems]".
    iMod (ghost_var_alloc (start k,@None nat)) as (η) "Hv".
    iMod (ghost_var_alloc a) as (p) "Hp".
    iMod (ghost_var_alloc b) as (q) "Hq".
    iMod (ghost_var_alloc c) as (r) "Hr".
    iPoseProof (run_case γ η s k p q r a b c with
      "[Ht Hitems] Hp Hq Hr [Hs Hfacts Hv]") as "H".
    { rewrite /receive /items /list_roots. iFrame. by iPureIntro. }
    { iExists _. by iFrame. }
    iMod (available γ η _ _ with "H") as (out) "[_ H]". by iExists γ,η,p,q,r.
  Qed.

  (* A two-item input leaves the third slot untouched. Both results
     are independent of the original tuple and its receiver loans. *)
  Theorem committed c :
    ⊢ |==> ∃ γ η p q r, held γ Double ∗
      pointer p escaped_bytes ∗ root γ escaped_bytes ∗
      pointer q new_text ∗ root γ new_text ∗ cell r c ∗
      state γ η (final Double StringResult) None.
  Proof.
    iMod (realize_case Double StringResult None None c) as (γ η p q r) "(Hi & Hslots & Hw)".
    iDestruct "Hslots" as "([_ [Hp Hx]] & [_ [Hq Hy]] & [_ Hr] & _)".
    iModIntro. iExists γ,η,p,q,r. by iFrame.
  Qed.

  (* PyErr_GetRaisedException moves the pending exception out before
     retrying the lookup. Conversion cleanup cleared both registered
     cells but left the updated class member in place. *)
  Theorem retry c :
    ⊢ |==> ∃ γ η p q r, held γ Rollback ∗
      cleared p ∗ cleared q ∗ cell r c ∗ root γ value_error ∗ root γ new_text ∗
      state γ η (next (final Rollback StringResult)) None.
  Proof.
    iMod (realize_case Rollback StringResult None None c) as (γ η p q r) "(Hi & Hslots & Hw)".
    iDestruct "Hslots" as "([_ Hp] & [_ Hq] & [_ Hr] & _)".
    iPoseProof (take_ok γ heap η) as "#Htake".
    iPoseProof ("Htake" $! (final Rollback StringResult) (Some value_error) with "Hw") as "H".
    iMod (realize_take γ heap η _ _ with "H") as (v) "[[_ He] Hw]".
    iDestruct "Hi" as "[Ht [Hx Htail]]".
    iPoseProof (run_next γ η (final Rollback StringResult) (proj2 mutation_survives)
      with "Hx Hw") as "H".
    iMod (resolve_available γ η _ _ with "H") as (out) "(_ & Hx & Hy & Hw)".
    iModIntro. iExists γ,η,p,q,r.
    iSplitL "Ht Hx Htail"; first by iFrame. by iFrame.
  Qed.
End Parse.
