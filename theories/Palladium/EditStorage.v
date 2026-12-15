From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result BuilderProfile.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import ListEdits.

Section Edit.
  Context {A : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable resolve : A -> Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable w : sequence_world Id.
  Variable roots : gmultiset Id.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Local Notation row xs := (published γ η x 1 header ListPayload xs).
  Local Notation store := (sequence_store γ η).
  Local Notation changed xs := (put_payload w x header (Published ListPayload xs)).
  Local Definition policy := BuilderProfile (λ _, sequence_class header) (λ _, 0%Z)
    (λ _, x) (λ _, x).
  Local Notation effects := (builder_effects policy).

  (* Temporary roots are private to this call. The insertion profile
     preserves the temporary. Replacement consumes it and produces a
     root for the displaced item, even on a self-replacement. *)
  Theorem edit_store op xs :
    (∀ a, live (sequence_heap w) (resolve a)) ->
    edit_items resolve op items = Some xs ->
    store w roots -∗ row items ==∗ store (changed xs) roots ∗ row xs.
  Proof.
    iIntros (Hlive Hresult) "Hs Hpub".
    destruct op as [a|n a|n a|]; simpl in Hresult.
    - injection Hresult as <-.
      iMod (root_from_sequence _ _ _ _ _ (Hlive a) with "Hs") as "[Hs Hy]".
      iMod (append_list effects with "Hs Hpub Hy") as "(Hs & Hpub & Hy & _)".
      iMod (release_sequence_root with "Hs Hy") as "Hs".
      have Heq : (roots ⊎ {[+ resolve a +]}) ∖ {[+ resolve a +]} = roots by multiset_solver.
      by rewrite Heq; iFrame.
    - injection Hresult as <-.
      iMod (root_from_sequence _ _ _ _ _ (Hlive a) with "Hs") as "[Hs Hy]".
      iMod (insert_list effects _ _ _ _ _ _ _ n with "Hs Hpub Hy") as "(Hs & Hpub & Hy & _)".
      iMod (release_sequence_root with "Hs Hy") as "Hs".
      have Heq : (roots ⊎ {[+ resolve a +]}) ∖ {[+ resolve a +]} = roots by multiset_solver.
      by rewrite Heq; iFrame.
    - destruct (at_index items n) as [old|] eqn:Hhit; last discriminate.
      injection Hresult as <-. iMod (root_from_sequence _ _ _ _ _ (Hlive a) with "Hs") as "[Hs Hy]".
      iMod (replace_list effects _ _ _ _ _ _ _ n old _ Hhit with "Hs Hpub Hy")
        as "(Hs & Hpub & Hold & _)".
      iMod (release_sequence_root with "Hs Hold") as "Hs".
      have Heq : exchanged (roots ⊎ {[+ resolve a +]}) (resolve a) (Some old) ∖
        {[+ old +]} = roots by rewrite /exchanged; multiset_solver.
      by rewrite Heq; iFrame.
    - injection Hresult as <-.
      iMod (reverse_list effects (λ _ _ _ _, False) with "Hs Hpub") as "(Hs & Hpub & _)".
      by iFrame.
  Qed.
End Edit.
