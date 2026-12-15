From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Methods MethodItems.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods ItemCalls Publication ObjectCall.
Require SnakeEyes.Iris.Sequence.

Section Slots.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type} {m : Z}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : item_methods W Id E.
  Variable base : sequence_model W Id E m.
  Variable wrapper : sequence_action -> W -> Id -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation installed := (method_sequence methods protocol base wrapper).
  Local Notation reader := (item_call_spec runtime hold no_loan hold).
  Local Notation writer := (item_call_spec runtime (writing hold) no_loan no_loan).
  Local Notation read := (λ (x : Id) (_ : Z) w, wrapper Fetch w x).
  Local Notation update := (λ (a : Id * option Id) (_ : Z) w,
    wrapper (match a.2 with Some _ => Assign | None => Delete end) w a.1).

  (* Re-read the selected implementation after a negative-index
     adjustment, since the length handler can replace a method. *)
  Lemma install_sequence_fetch select method native :
    item_choice_spec runtime hold no_loan read select -∗
    reader (sequence_fetch methods protocol) method -∗
    selected_item_spec runtime hold no_loan hold read (read_item base) false native -∗
    reader (read_item installed) (item_selection select (λ b : bool, if b then method else native)).
  Proof.
    iIntros "#Hread #Hmethod #Hnative".
    iApply (implement_selection runtime hold no_loan hold read
      (λ (b : bool) x i w, if b then sequence_fetch methods protocol x i w else read_item base x i w) _ _
      with "Hread []").
    iIntros "!>" ([|]); last iExact "Hnative".
    iApply (selected_item with "Hmethod").
  Qed.

  Lemma install_sequence_update select method native :
    item_choice_spec runtime (writing hold) no_loan update select -∗
    writer (λ a, sequence_update methods protocol a.2 a.1) method -∗
    selected_item_spec runtime (writing hold) no_loan no_loan update
      (λ a, write_item base a.2 a.1) false native -∗
    writer (λ a, write_item installed a.2 a.1)
      (item_selection select (λ b : bool, if b then method else native)).
  Proof.
    iIntros "#Hread #Hmethod #Hnative".
    iApply (implement_selection runtime (writing hold) no_loan no_loan update
      (λ (b : bool) a i w, if b then sequence_update methods protocol a.2 a.1 i w
        else write_item base a.2 a.1 i w) _ _ with "Hread []").
    iIntros "!>" ([|]); last iExact "Hnative".
    iApply (selected_item with "Hmethod").
  Qed.
End Slots.

Section Public.
  Context {Σ : gFunctors} {W O E : Type} {m : Z}.
  Variable model : sequence_model W O E m.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation receiver := (logical_handle hold).
  Local Notation updates := (item_call_spec runtime (writing hold) no_loan no_loan
    (λ a i w, sequence_write model a.2 a.1 w i)).

  Lemma publish_fetch {V} (denotes : V -> option O -> Prop) (owns : O -> O -> iProp Σ)
      entry publish :
    item_call_spec runtime hold no_loan hold (λ x i w, sequence_read model x w i) entry -∗
    publication_spec runtime hold denotes owns publish -∗
    Iris.Sequence.get_spec runtime receiver (@eq Z) model
      (owned_binding denotes owns (publish_binding entry publish)).
  Proof.
    iIntros "#H #Hpub !>" (p i x w j ->) "[-> Hx] Hw".
    iApply (publish_run runtime hold denotes owns entry publish (x,j)
      (λ before, sequence_read model x before j) w (λ _ _, receiver x x) with "Hpub").
    iPoseProof ("H" $! x j w with "Hx [] Hw") as "Hrun"; first done.
    iApply (run_effect_wand with "Hrun"). iIntros (out after _) "(Hx & _ & Hr)". by iFrame.
  Qed.

  Lemma publish_set entry :
    updates entry -∗ Iris.Sequence.set_spec runtime receiver (@eq Z) model
      (reindex_binding entry (λ a : O * Z * O, ((a.1.1,Some a.2),a.1.2))).
  Proof.
    iIntros "#H !>" (p i q x y w j ->) "[-> Hx] [-> Hy] Hw".
    iPoseProof ("H" $! (x,Some y) j w with "[Hx Hy] [] Hw") as "Hrun"; [by iFrame|done|].
    iApply (run_effect_wand with "Hrun"). iIntros (out after _) "([Hx Hy] & _)". by iFrame.
  Qed.

  Lemma publish_delete entry :
    updates entry -∗ Iris.Sequence.delete_spec runtime receiver (@eq Z) model
      (reindex_binding entry (λ a : O * Z, ((a.1,None),a.2))).
  Proof.
    iIntros "#H !>" (p i x w j ->) "[-> Hx] Hw".
    iPoseProof ("H" $! (x,None) j w with "[Hx] [] Hw") as "Hrun"; [by iFrame|done|].
    iApply (run_effect_wand with "Hrun"). iIntros (out after _) "([Hx _] & _)". by iFrame.
  Qed.
End Public.
