From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList VectorArguments.

Section Cover.
  Context {Handle : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable receive : Handle -> Id -> iProp Σ.
  Variable denotes : Handle -> Id -> Prop.
  Hypothesis identifies : ∀ p x, receive p x -∗ ⌜denotes p x⌝ ∗ root γ x.

  (* Membership in the loan list is enough for facts about an
     occurrence. No injectivity of handles or uniqueness of indices. *)
  Lemma covered_values h rs loans args :
    covers loans args ->
    object_store γ h rs -∗ borrowed_list receive loans -∗
    ⌜Forall (λ a, denotes a.1 a.2) args ∧ Forall (live h) args.*2⌝.
  Proof.
    induction args as [|[p x] args IH].
    - iIntros "_ _ _". by iPureIntro; split; constructor.
    - iIntros (Hcovers) "Hs Hloans".
      iDestruct (borrowed_argument receive _ _ p x Hcovers with "Hloans") as "[Hx Hclose]";
        first by left.
      iAssert (⌜denotes p x ∧ live h x⌝)%I as %[Haddress Hx].
      { iDestruct (identifies with "Hx") as "[%Haddr Hx]".
        iDestruct (root_live with "Hs Hx") as %Hlive. done. }
      iDestruct (IH with "Hs (Hclose Hx)") as %[Hargs Hlive].
      { intros y Hy. apply Hcovers. by right. }
      iPureIntro. split; by constructor.
  Qed.

  Context {W E : Type}.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ heap rest).

  (* The private roots can outlive arbitrary callback effects. Returning
     them removes one occurrence apiece from the current multiset. *)
  Lemma lend_live w xs :
    Forall (live (heap w)) xs ->
    runtime w None ==∗ list_roots γ xs ∗ runtime w None ∗
      (∀ after err, list_roots γ xs -∗ runtime after err ==∗ runtime after err).
  Proof.
    iIntros (Hlive) "Hw". iDestruct "Hw" as (rs) "[Hs Hr]".
    iMod (acquire_list_roots _ _ _ _ Hlive with "Hs") as "[Hs Hxs]". iModIntro.
    iFrame "Hxs". iSplitL "Hs Hr". { iExists _. by iFrame. }
    iIntros (after err) "Hxs Hw". iDestruct "Hw" as (rs') "[Hs Hr]".
    iMod (release_list_roots with "Hs Hxs") as "Hs". iModIntro.
    iExists _. by iFrame.
  Qed.

  Lemma lend_roots w loans args :
    covers loans args ->
    borrowed_list receive loans -∗ runtime w None ==∗
    ⌜Forall (λ a, denotes a.1 a.2) args ∧ Forall (live (heap w)) args.*2⌝ ∗
      list_roots γ args.*2 ∗ runtime w None ∗
      (∀ after err, list_roots γ args.*2 -∗ runtime after err ==∗
        borrowed_list receive loans ∗ runtime after err).
  Proof.
    iIntros (Hcovers) "Hl Hw".
    iAssert (⌜Forall (λ a, denotes a.1 a.2) args ∧ Forall (live (heap w)) args.*2⌝)%I
      as %[Hds Hlive].
    { iDestruct "Hw" as (rs) "[Hs _]". by iApply (covered_values _ _ _ _ Hcovers with "Hs Hl"). }
    iMod (lend_live _ _ Hlive with "Hw") as "(Hxs & Hw & Hclose)". iModIntro.
    iFrame "Hxs Hw". iSplit; first done.
    iIntros (after err) "Hxs Hw". iFrame "Hl". by iApply ("Hclose" with "Hxs Hw").
  Qed.
End Cover.

Lemma same_positions {Id} (args : list (Id * Id)) :
  Forall (λ a, a.1 = a.2) args -> args.*1 = args.*2.
Proof. intros H. induction H; first done. simpl. by f_equal. Qed.
