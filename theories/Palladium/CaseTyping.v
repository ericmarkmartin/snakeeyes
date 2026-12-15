From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Refinement
  ReturnObject ReturnTyping FrameTyping CaseAnalysis.

(* A success prediction may describe a scalar directly or defer a
   class-dependent observation to the post-state. A propagated
   exception already carries its actual identity. *)
Definition case_result {W A Id} (resolve : A -> W -> outcome Id) w (r : api_result A Id) :=
  match r with Returned a => resolve a w | Raised e => Raised e end.

Section Post.
  Context {Σ : gFunctors} {W A S Id : Type}.
  Variable owns : S -> W -> iProp Σ.
  Variable resolve : A -> W -> outcome Id.

  Definition case_post (paths : cases A Id S) w out : iProp Σ :=
    (∃ r s, ⌜(r,s) ∈ paths ∧ out = case_result resolve w r⌝ ∗ owns s w)%I.

  Lemma case_post_mono smaller larger :
    smaller ⊆ larger -> ∀ w out, case_post smaller w out ⊢ case_post larger w out.
  Proof.
    intros Hsub w out. iIntros "H". iDestruct "H" as (r s [Hin ->]) "Hs".
    iExists r, s. iFrame. iPureIntro. split; last done. by apply Hsub.
  Qed.
End Post.

Section Link.
  Context {W Slot F A S : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state (result_world W Id) Id),
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ ε : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable owns : S -> W -> iProp Σ.
  Variable resolve : A -> W -> outcome Id.
  Variable visit : Id -> S -> option (cases A Id S).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation post := (case_post owns resolve).
  Local Notation env := (environment Σ W Id).

  (* Each path has its own post-state resources. The success rule
     transfers them to the caller's environment once, even if the
     returned identity is an alias of an existing object. *)
  Definition caller_cases (source : cases Id Id S) next :=
    ∀ y s paths, (Returned y,s) ∈ source -> visit y s = Some paths ->
      ∃ Δ : env, names Δ = [y] ∧ typed m γ ε heap extra Δ next (post paths) ∧
        ∀ w, core w None -∗ owns s w -∗ core w None ∗ evidence Δ w.

  Theorem chain_typed (Γ : env) body P next source all :
    Γ ≠ [] -> object_typed m γ δ heap extra Γ [] body P ->
    (∀ w r, P w r -∗ ∃ s, ⌜(r,s) ∈ source⌝ ∗ owns s w) ->
    caller_cases source next ->
    chain_cases visit source = Some all ->
    linked_typed m γ δ ε heap extra Γ body next (post all).
  Proof.
    intros Hne Hfirst Hclass Hcaller Hrun. split; first done.
    exists P. split; first done. split.
    - iIntros (w y) "Hw HP".
      iDestruct (Hclass w (Returned y) with "HP") as (s Hin) "Hs".
      destruct (case_covered _ _ _ _ _ Hrun Hin) as (paths & Hstep & Hsub).
      destruct (Hcaller y s paths Hin Hstep) as (Δ & Hnames & Htyped & Hevidence).
      iExists Δ. iSplit; first done. iSplit; last by iApply (Hevidence with "Hw Hs").
      iPureIntro. eapply typed_post; first exact Htyped. by apply case_post_mono.
    - iIntros (w e) "HP".
      iDestruct (Hclass w (Raised e) with "HP") as (s Hin) "Hs".
      destruct (case_covered _ _ _ _ _ Hrun Hin) as (paths & [= <-] & Hsub).
      iExists (Raised e), s. iFrame "Hs". iPureIntro. split; last done.
      apply Hsub. by apply elem_of_cons; left.
  Qed.
End Link.
