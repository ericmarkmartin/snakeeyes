From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number SequenceStorage DictStorage
  Mutation SetRemoval SetStorage LinearSet LinearSearch LinearAdd LinearRemoval.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles Realization Keyed Reference
  ObjectCall RealizeOwned SetState SetQuery LinearAdd LinearRemoval SetRealization.

Section Runs.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Variable target exc : Id.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (x key : Id).
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable negative : Id.
  Local Notation impl := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation family := (table_family impl SetTable).
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation receive := (graph_handle γ).

  Lemma perform_keyed {A} (allowed : state -> Id -> Id -> Prop)
      (action : Id -> Id -> effect state A Id) entry x key w out after :
    allowed w x key -> effect_at (action x key) w out after ->
    realizable entry -> keyed_spec runtime receive receive allowed action entry -∗
    hold x -∗ hold key -∗ runtime w None ==∗
    ∃ reply, ⌜reply = out⌝ ∗ hold x ∗ hold key ∗ runtime after (pending reply).
  Proof.
    iIntros (Hgood Hexact Hreal) "#Hentry Hx Hkey Hw".
    iPoseProof ("Hentry" $! x key x key w with "[//] [Hx] [Hkey] Hw") as "H"; [by iFrame|by iFrame|].
    iMod (Hreal (x,key) _ with "H") as (reply) "H".
    iDestruct "H" as (last Hrun) "([[_ Hx] [_ Hkey]] & Hw)".
    apply Hexact in Hrun as [-> ->]. iModIntro. iExists out. by iFrame.
  Qed.

  Lemma perform_add w x key :
    good w x -> hold x -∗ hold key -∗ runtime w None ==∗
    hold x ∗ hold key ∗ runtime (inserted common w x key) None.
  Proof.
    iIntros (Hgood) "Hx Hkey Hw".
    iMod (perform_keyed (λ w x _, good w x) (add_key impl) _ x key w _ _ Hgood
      (insert_at common target negative exc w x key Hgood)
      (realize_add γ η κ ζ common) with "[] Hx Hkey Hw") as (reply ->) "H".
    - iApply add_correct.
    - done.
  Qed.

  Local Notation hit w x key := (bool_decide (key ∈ members (table w x))).

  Lemma perform_contains w x key :
    good w x -> hold x -∗ hold key -∗ runtime w None ==∗
    ∃ reply : api_result bool Id, ⌜reply = Returned (hit w x key)⌝ ∗
      hold x ∗ hold key ∗ runtime w (pending reply).
  Proof.
    iIntros (Hgood) "Hx Hkey Hw".
    iApply (perform_keyed (λ w x _, family w x) (key_call impl (ContainsKey SetTable))
      _ x key w _ _ (conj eq_refl Hgood) (contains_at _ _ _ _ _ _ _ Hgood)
      (SetRealization.realize_contains γ η κ ζ common) with "[] Hx Hkey Hw").
    iApply contains_correct.
  Qed.

  Lemma perform_discard w x key :
    good w x -> hold x -∗ hold key -∗ runtime w None ==∗
    ∃ reply : api_result bool Id, ⌜reply = Returned (hit w x key)⌝ ∗
      hold x ∗ hold key ∗ runtime (discarded w x key) (pending reply).
  Proof.
    iIntros (Hgood) "Hx Hkey Hw".
    iApply (perform_keyed (λ w x _, good w x) (key_call impl DiscardKey)
      _ x key w _ _ Hgood (discard_at _ _ _ _ _ _ _ Hgood)
      (SetRealization.realize_discard γ η κ ζ common) with "[] Hx Hkey Hw").
    iApply discard_correct.
  Qed.

  Lemma perform_clear w x :
    good w x -> hold x -∗ runtime w None ==∗ hold x ∗ runtime (cleared w x) None.
  Proof.
    iIntros (Hgood) "Hx Hw".
    iPoseProof (clear_correct γ η κ ζ δ target exc common negative) as "#Hclear".
    iPoseProof ("Hclear" $! x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iMod (SetRealization.realize_clear γ η κ ζ x _ with "H") as (_) "[[_ Hx] H]".
    iDestruct "H" as (after Hclear) "Hw".
    apply (clear_at _ _ _ _ _ _ _ Hgood) in Hclear. subst after. by iFrame.
  Qed.

  (* Realize the underlying publisher before forgetting the physical
     result. On success the caller receives the actual transferred root. *)
  Lemma perform_pop w x out after :
    good w x -> effect_at (pop_key impl x) w out after ->
    hold x -∗ runtime w None ==∗
    ∃ value, result_reference (@eq (option Id)) receive out value ∗
      hold x ∗ runtime after (pending out).
  Proof.
    iIntros (Hgood Hexact) "Hx Hw".
    iPoseProof (pop_correct γ η κ ζ δ target exc common negative) as "#Hpop".
    iPoseProof ("Hpop" $! x x w with "[//] [Hx] Hw") as "H"; first by iFrame.
    iMod (run_owned (@eq (option Id)) receive _ x _ (SetRealization.realize_pop γ η κ ζ δ exc)
      with "H") as (reply v) "[Hr H]". iDestruct "H" as (last Hrun) "[[_ Hx] Hw]".
    apply Hexact in Hrun as [-> ->]. iModIntro. iExists v. by iFrame.
  Qed.

  Lemma perform_take w x i key :
    good w x -> next (table w x) (cursor w x) = Some (i,key) ->
    hold x -∗ runtime w None ==∗ hold x ∗ hold key ∗ runtime (removed w x i (i + 1)) None.
  Proof.
    iIntros (Hgood Hnext) "Hx Hw".
    iMod (perform_pop w x _ _ Hgood (pop_at _ _ _ _ _ _ _ _ Hgood Hnext)
      with "Hx Hw") as (v) "(Hr & Hx & Hw)".
    iDestruct (reference_exact γ (Some key) v with "Hr") as "[_ Hk]". by iFrame.
  Qed.

  Lemma perform_empty w x :
    good w x -> members (table w x) = [] ->
    hold x -∗ runtime w None ==∗ hold x ∗ runtime w (Some exc).
  Proof.
    iIntros (Hgood Hempty) "Hx Hw".
    iMod (perform_pop w x _ _ Hgood (pop_empty _ _ _ _ _ _ Hgood Hempty)
      with "Hx Hw") as (v) "(_ & Hx & Hw)". by iFrame.
  Qed.
End Runs.
