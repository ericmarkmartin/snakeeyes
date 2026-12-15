From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Lookup Mutation Subscript.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods ObjectCall Publication
  ItemCalls Keyed.
Require SnakeEyes.Iris.Lookup SnakeEyes.Iris.Mutation.

Section Reads.
  Context {Σ : gFunctors} {W O E : Type} {m : Z}.
  Variable model : subscript_model W O E m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation op := (binding Σ (O * O) result).
  Local Notation path := (subscription_path model).
  Local Notation selected := (selected_item_spec runtime hold hold hold path).
  Local Notation actions := (read_path model).
  Local Notation items := (indexed_items model).

  Definition read_steps (mapping : op) (convert : binding Σ O (api_result Z E))
      (indexed : binding Σ (O * Z) result) (alias class : op) (fail : subscription_fault -> op)
      choice : op :=
    match choice with
    | MappingRead => mapping
    | SequenceRead => index_binding convert indexed
    | CreateAlias => alias
    | ClassRead => class
    | ReadFailure why => fail why
    end.

  Lemma implement_subscript read mapping convert indexed alias class fail :
    item_choice_spec runtime hold hold path read -∗
    selected (read_mapping model) MappingRead mapping -∗
    index_spec runtime hold (extract_index model) convert -∗
    item_call_spec runtime hold no_loan hold (λ x i w, sequence_read items x w i) indexed -∗
    selected (generic_alias model) CreateAlias alias -∗
    selected (actions ClassRead) ClassRead class -∗
    (□ ∀ why, selected (actions (ReadFailure why)) (ReadFailure why) (fail why)) -∗
    item_call_spec runtime hold hold hold (subscript model)
      (item_selection read (read_steps mapping convert indexed alias class fail)).
  Proof.
    iIntros "#Hread #Hmap #Hconvert #Hindexed #Halias #Hclass #Hfail".
    iApply (implement_selection runtime hold hold hold path actions _ _ with "Hread []").
    iIntros "!>" (choice). destruct choice as [| | | |why].
    - iExact "Hmap".
    - iApply (selected_item runtime hold hold hold path (actions SequenceRead) _ _).
      iApply (implement_indexed runtime hold hold hold (extract_index model)
        (λ x i w, sequence_read items x w i) convert indexed with "Hconvert Hindexed").
    - iExact "Halias".
    - iExact "Hclass".
    - by iApply ("Hfail" $! why).
  Qed.

  Lemma publish_subscript {V} (base : lookup_model W O E) unicode
      (denotes : V -> option O -> Prop) (owns : O -> O -> iProp Σ) entry publish :
    item_call_spec runtime hold hold hold (subscript model) entry -∗
    publication_spec runtime hold denotes owns publish -∗
    Iris.Lookup.get_spec (subscript_lookups model base) runtime (logical_handle hold) unicode Item
      (owned_binding denotes owns (publish_binding entry publish)).
  Proof.
    iIntros "#Hread #Hpub !>" (p q x k w _) "[-> Hx] [-> Hk] Hw".
    iApply (publish_run runtime hold denotes owns entry publish (x,k)
      (subscript model x k) w (λ _ _, logical_handle hold x x ∗ logical_handle hold k k)%I
      with "Hpub").
    iApply (run_effect_wand with "(Hread Hx Hk Hw)"). iIntros (out after _) "(Hx & Hk & Hr)".
    by iFrame.
  Qed.
End Reads.

Section Writes.
  Context {Σ : gFunctors} {W O E : Type} {m : Z}.
  Variable model : subscript_model W O E m.
  Variable base : write_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation arg := (O * option O)%type.
  Local Notation result := (api_result unit E).
  Local Notation op := (binding Σ (arg * O) result).
  Local Notation writer := (writing hold).
  Local Notation path := (λ a : arg, update_path model a.2 a.1).
  Local Notation selected := (selected_item_spec runtime writer hold no_loan path).
  Local Notation actions := (λ tag (a : arg), update_at model base tag a.2 a.1).
  Local Notation items := (indexed_items model).
  Local Notation indexed_update := (λ (a : arg) i w, sequence_write items a.2 a.1 w i).
  Local Notation writes := (subscript_writes model base).
  Local Notation spec := (item_call_spec runtime writer hold no_loan
    (λ a, update_item model base a.2 a.1)).

  Definition update_steps (mapping : op) (convert : binding Σ O (api_result Z E))
      (indexed : binding Σ (arg * Z) result) (bad unsupported : op) choice : op :=
    match choice with
    | MappingUpdate => mapping
    | SequenceUpdate => index_binding convert indexed
    | BadUpdateIndex => bad
    | UnsupportedUpdate => unsupported
    end.

  Lemma implement_update read mapping convert indexed bad unsupported :
    item_choice_spec runtime writer hold path read -∗
    selected (actions MappingUpdate) MappingUpdate mapping -∗
    index_spec runtime hold (extract_index model) convert -∗
    item_call_spec runtime writer no_loan no_loan indexed_update indexed -∗
    selected (actions BadUpdateIndex) BadUpdateIndex bad -∗
    selected (actions UnsupportedUpdate) UnsupportedUpdate unsupported -∗
    spec (item_selection read (update_steps mapping convert indexed bad unsupported)).
  Proof.
    iIntros "#Hread #Hmap #Hconvert #Hindexed #Hbad #Hunsupported".
    iApply (implement_selection runtime writer hold no_loan path actions _ _ with "Hread []").
    iIntros "!>" (choice). destruct choice.
    - iExact "Hmap".
    - iApply (selected_item runtime writer hold no_loan path (actions SequenceUpdate) _ _).
      iApply (implement_indexed runtime writer hold no_loan (extract_index model)
        indexed_update convert indexed with "Hconvert Hindexed").
    - iExact "Hbad".
    - iExact "Hunsupported".
  Qed.

  Definition set_arguments (a : O * O * O) := ((a.1.1,Some a.2),a.1.2).
  Definition delete_arguments (a : O * O) := ((a.1,@None O),a.2).

  Lemma set_item_spec entry :
    spec entry -∗ Iris.Mutation.set_spec runtime (logical_handle hold) writes ItemWrite
      (reindex_binding entry set_arguments).
  Proof.
    iIntros "#H !>" (p q r x k v w _) "[-> Hx] [-> Hk] [-> Hv] Hw".
    iPoseProof ("H" $! (x,Some v) k w with "[Hx Hv] Hk Hw") as "Hstep"; first by iFrame.
    iApply (run_wand entry with "Hstep"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hrun) "([ [Hx Hv] [Hk _] ] & Hw)".
    iExists after. iFrame. iPureIntro. split; [by apply update_item_exact|done].
  Qed.

  Lemma delete_item_spec entry :
    spec entry -∗ Iris.Mutation.delete_spec runtime (logical_handle hold) writes ItemWrite
      (reindex_binding entry delete_arguments).
  Proof.
    iIntros "#H !>" (p q x k w _) "[-> Hx] [-> Hk] Hw".
    iPoseProof ("H" $! (x,None) k w with "[Hx] Hk Hw") as "Hstep"; first by iFrame.
    iApply (run_wand entry with "Hstep"). iIntros (out) "Hout".
    iDestruct "Hout" as (after Hrun) "([ [Hx _] [Hk _] ] & Hw)".
    iExists after. iFrame. iPureIntro. split; [by apply update_item_exact|done].
  Qed.
End Writes.
