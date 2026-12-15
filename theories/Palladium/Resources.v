From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size Publication.
From SnakeEyes.Palladium Require Import Language Execution Binding.

(* Each local owns one root. Its refinement can additionally hold a
   linear payload permission or a pure fact about the current world.
   Copy duplicates the root but leaves the refinement with its owner. *)
Definition refinement (Σ : gFunctors) W Id := W -> Id -> iProp Σ.
Definition environment Σ W Id := list (Id * refinement Σ W Id).
Definition unknown {Σ W Id} : refinement Σ W Id := λ _ _, emp%I.
Definition names {Σ W Id} (Γ : environment Σ W Id) := Γ.*1.
Definition evidence {Σ W Id} (Γ : environment Σ W Id) (w : W) :=
  ([∗ list] t ∈ Γ, t.2 w t.1)%I.
Definition postcondition (Σ : gFunctors) W Id := W -> outcome Id -> iProp Σ.

Section State.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation runtime := (physical δ core).
  Implicit Types (Γ : environment Σ W Id) (xs : list Id) (x : Id) (w : W).

  Definition frame Γ w :=
    (list_roots γ (names Γ) ∗ evidence Γ w ∗ runtime w None)%I.

  Definition returns (Q : postcondition Σ W Id) (out : outcome Id) :=
    (∃ after, runtime after (pending_error out) ∗ Q after out)%I.

  Lemma copy_frame Γ w x :
    x ∈ names Γ -> frame Γ w ==∗ frame ((x,unknown)::Γ) w.
  Proof.
    iIntros (Hin) "(Hlocals & Htypes & Htoken & Hg & Hextra)".
    iDestruct "Hg" as (rs) "[Hs He]".
    iMod (retain_list_member γ _ _ _ x Hin with "Hs Hlocals") as "(Hs & Hlocals & Hx)".
    iModIntro. rewrite /frame /names fmap_cons list_roots_cons /evidence big_sepL_cons.
    iFrame "Hx Hlocals Htypes Htoken Hextra".
    iExists _. by iFrame.
  Qed.

  Lemma release_frame xs w err :
    list_roots γ xs -∗ runtime w err ==∗ runtime w err.
  Proof.
    iIntros "Hlocals (Ht & Hg & Hextra)". iDestruct "Hg" as (rs) "[Hs He]".
    iMod (release_list_roots with "Hs Hlocals") as "Hs".
    iModIntro. iFrame "Ht Hextra". iExists _. by iFrame.
  Qed.

  Section Operations.
    Context {A : Type}.
    Local Notation result := (api_result A Id).
    Variable action : Id -> W -> result -> W -> Prop.
    Variable Γ : environment Σ W Id.
    Variable x : Id.
    Variable K : W -> result -> iProp Σ.
    Local Notation entry := (transition_binding δ action).

    Definition operation_typed :=
      ∀ w, root γ x -∗ runtime w None -∗ evidence Γ w -∗
        run entry x (λ out, ∃ after, root γ x ∗
          runtime after (pending_error out) ∗ K after out)%I.

    (* This rule transfers a mutable permission to the callback. Its
       postcondition must reconstruct the environment after each result. *)
    Lemma typed_by_update :
      (∀ w, root γ x -∗ core w None -∗ evidence Γ w -∗
        ⌜enabled action x w⌝ ∗ (∀ out after, ⌜action x w out after⌝ ==∗
          root γ x ∗ core after (pending_error out) ∗ K after out)) ->
      operation_typed.
    Proof.
      iIntros (Hupdate w) "Hx [Ht Hw] Htypes".
      iDestruct (Hupdate w with "Hx Hw Htypes") as "[%Hen Hstep]".
      iExists w. iFrame "Ht". iSplit; first done. iIntros (r after Hr) "Ht".
      iMod ("Hstep" $! r after with "[]") as "(Hx & Hw & HK)"; first done.
      iModIntro. iExists after. by iFrame.
    Qed.

    (* A shared runtime contract can instead frame the refinements
       across the operation. The premise P is checked before dispatch. *)
    Lemma typed_by_contract (P : W -> Prop) :
      (⊢ unary_spec runtime (logical_handle (root γ)) action entry) ->
      (∀ w, core w None -∗ evidence Γ w -∗ ⌜P w⌝) ->
      (∀ w out after, P w -> action x w out after -> evidence Γ w -∗ K after out) ->
      operation_typed.
    Proof.
      iIntros (Hapi Hpre Hpost w) "Hx Hw Htypes".
      iAssert ⌜P w⌝%I as %Hok.
      { iDestruct "Hw" as "[_ Hw]". by iApply (Hpre w with "Hw Htypes"). }
      iPoseProof Hapi as "#Hapi".
      iApply (run_unary runtime (logical_handle (root γ)) action entry x x w _ with "Hapi [Hx] Hw").
      { iFrame. done. }
      iIntros (out after Hstep) "[_ Hx] Hw".
      iExists after. iFrame. by iApply (Hpost w out after Hok Hstep).
    Qed.

    Lemma run_typed w :
      operation_typed -> x ∈ names Γ -> frame Γ w -∗ run entry x (λ out, ∃ after,
        list_roots γ (names Γ) ∗ runtime after (pending_error out) ∗ K after out)%I.
    Proof.
      iIntros (Htyped Hin) "(Hlocals & Htypes & Hw)".
      iDestruct (big_sepL_elem_of_acc _ _ x Hin with "Hlocals") as "[Hx Hrest]".
      iPoseProof (Htyped w with "Hx Hw Htypes") as "H".
      iApply (run_wand entry with "H"). iIntros (out) "H".
      iDestruct "H" as (after) "(Hx & Hw & HK)". iExists after.
      iFrame "Hw HK". by iApply "Hrest".
    Qed.
  End Operations.
End State.
