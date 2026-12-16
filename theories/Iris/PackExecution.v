From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects SequenceStorage BuilderProfile
  TuplePack Packing.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Loan Publication
  Ownership RootList GraphHandles RealizePublication Packing PackState Methods.

(* A list of repeated identities can be read through a smaller list of
   loans. Keep the original multiplicities for both lists. *)
Definition identities {Id} (items : list Id) := (λ x, (x,x)) <$> items.

Lemma identities_same {Id} (items : list Id) :
  (identities items).*1 = items ∧ (identities items).*2 = items.
Proof.
  induction items as [|x xs [H1 H2]]; first done.
  change (x :: (identities xs).*1 = x :: xs ∧ x :: (identities xs).*2 = x :: xs).
  by rewrite H1 H2.
Qed.

Lemma identities_covered {Id} (loans items : list Id) :
  covers loans items -> covers (identities loans) (identities items).
Proof.
  intros Hcover p Hp. apply list_elem_of_fmap in Hp as (x & -> & Hx).
  apply list_elem_of_fmap. exists x. by split; last apply Hcover.
Qed.

Lemma identity_roots `{Countable Id, !objectsG Σ Id} γ (items : list Id) :
  borrowed_list (graph_handle γ) (identities items) ⊣⊢ list_roots γ items.
Proof.
  induction items as [|x xs IH]; first done.
  change (borrowed_list (graph_handle γ) ((x,x) :: identities xs) ⊣⊢ list_roots γ (x::xs)).
  rewrite /borrowed_list big_sepL_cons list_roots_cons.
  iSplit.
  - iIntros "[[_ $] Hxs]". by iApply IH.
  - iIntros "[Hx Hxs]". iSplitL "Hx"; first by iFrame. by iApply IH.
Qed.

Section Execution.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty : Id.
  Local Notation state := (packing_state policy γ η ρ empty).
  Local Notation receiver := (graph_handle γ).
  Local Notation model := (storage_packing (builder_effects policy) empty).
  Local Notation answer := (predict policy empty).

  Theorem pack_execution items loans w :
    covers loans items -> list_roots γ loans -∗ state w None ==∗
      ⌜pack model items w (answer items w).1 (answer items w).2⌝ ∗
      list_roots γ loans ∗ state (answer items w).2 (pending (answer items w).1) ∗
      success_refs (root γ) (answer items w).1.
  Proof.
    iIntros (Hcover) "Hl Hw".
    iPoseProof (run_pack policy γ η ρ empty (@eq Z) receiver identity_binding publish_logical
      (@eq (option Id)) receiver _ _ _ w eq_refl (identities_covered _ _ Hcover)
      with "[] [] [Hl] Hw") as "Hrun".
    - iApply logical_loan.
    - iApply logical_publication.
    - by rewrite identity_roots.
    - iMod (realize_pack policy γ η ρ empty (@eq Z) identity_binding publish_logical
        (@eq (option Id)) receiver realize_identity realize_logical _ _ with "Hrun") as (out) "[Hv H]".
      iDestruct "H" as (after [Hpack [-> ->]]) "[Hl Hw]".
      destruct (identities_same items) as [_ Heq]. rewrite Heq in Hpack.
      iEval (rewrite Heq) in "Hv". iEval (rewrite Heq) in "Hw".
      iDestruct "Hv" as (v) "Hv".
      iDestruct (reference_exact with "Hv") as "[_ Href]".
      iModIntro. iSplit; first done. rewrite -identity_roots. iFrame "Hl Hw".
      by destruct (answer items w).1.
  Qed.
End Execution.
