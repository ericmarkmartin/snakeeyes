From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length ContainerSize
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex GraphList
  GraphListEdit GraphSlot GraphSigned SignedScript GraphSize AppendLength.
From SnakeEyes.Iris Require Import Contract Effects GraphSignedExample GraphListExample AppendLength AppendLengthExample.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Size ContainerSize Array Reference Binding Status Exception.
From SnakeEyes.Examples.Length Require Import Code Proof.

Local Notation maximum := (max_int ssize_t).
Definition report_seven : length_value maximum := make_length (m:=maximum) 7 ltac:(done).

Section Slot.
  Context `{Countable Id, !refinedcG Σ}.
  Local Notation state := (queue_state Id).
  Local Notation result := (api_result (length_value maximum) Id).
  Local Notation pair append :=
    (int_binding (E:=Id) status_code (λ p, call_pair append p p)).
  Local Notation answer := (pure_binding (λ _ : unit, report_seven)).

  (* The generated C slot implements the same binding composition as
     the logical service. Both append arguments use the same pointer. *)
  Lemma body slot append p (Φ : result -> iProp Σ) :
    fntbl_entry slot (impl_client_append_box_length append) -∗
    run (chain_binding (pair append) answer) p Φ -∗ run (size_binding slot) p Φ.
  Proof.
    iIntros "Hslot H". iApply (wp_client_append_box_length with "Hslot").
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as ([[]|e] Hv) "H".
    - iLeft. iSplit; first done. iExists (Returned report_seven). by iFrame.
    - iRight. iSplit; first done. iExists (Raised e). by iFrame.
  Qed.

  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Local Notation sq := (AppendLength.callbacks cfg profile maximum report_seven).
  Local Notation mp := (AppendLength.mapping cfg maximum).
  Local Notation lookup := (GraphSize.lookup cfg maximum sq SignedScript.available ObjectSize).
  Local Notation slot_call := (method cfg profile maximum report_seven).
  Local Notation self := (λ x, related (AppendLength.append cfg profile x)).

  Definition self_spec append := list_call runtime receiver self (pair append).

  Lemma slot_contract slot append :
    fntbl_entry slot (impl_client_append_box_length append) -∗ self_spec append -∗
    list_call runtime receiver slot_call (size_binding slot).
  Proof.
    iIntros "#Hslot #Happend".
    iPoseProof (report_on_success runtime receiver cfg profile maximum report_seven (pair append)
      with "Happend") as "#H".
    iIntros "!>" (p x w Hyes) "Hp Hw".
    iApply (body slot append with "Hslot"). by iApply ("H" with "[//] Hp Hw").
  Qed.

  (* The dispatcher need only forward the current receiver to its
     selected function. For the selected subclass, this proof uses
     the generated callback body and the nested append contract. *)
  Variable slots : size_slot -> loc.
  Variable missing : loc.
  Local Notation forward api := (forwards_to_handler runtime receiver lookup
    (λ s, size_binding (slots s)) (size_binding missing) (size_binding api)).
  Local Notation installed append :=
    (fntbl_entry (slots SequenceMethod) (impl_client_append_box_length append)).
  Local Notation size := (AppendLength.size cfg profile maximum report_seven ObjectSize).

  Lemma selected api append p x w h xs out after :
    subclass cfg w x h xs ->
    effect_at (size x) w out after ->
    forward api -∗ installed append -∗ self_spec append -∗ receiver p x -∗ runtime w None -∗
    run (size_binding api) p (λ r, ⌜r = out⌝ ∗ receiver p x ∗ runtime after (pending out))%I.
  Proof.
    iIntros (Hsub Hdone) "#Hapi Hslot Happend Hp Hw".
    have Hroute := proj1 (selection cfg profile maximum report_seven w x h xs Hsub).
    have Henabled : SignedScript.available w x = true
      by rewrite /SignedScript.available (proj2 (target_exact _ _ _ _) (proj1 Hsub)).
    iPoseProof (slot_contract (slots SequenceMethod) append with "Hslot Happend") as "#Hmethod".
    iApply ("Hapi" $! p x w with "Hp Hw"). iIntros "Hp Hw".
    rewrite /selected_handler Hroute.
    iPoseProof ("Hmethod" $! p x w with "[//] Hp Hw") as "H".
    iApply (run_wand (size_binding (slots SequenceMethod)) with "H").
    iIntros (r) "H". iDestruct "H" as (last Hr) "[Hp Hw]".
    have Hstep := proj2 (GraphSize.selected cfg maximum sq SignedScript.available mp
      ObjectSize SequenceMethod w x r last Hroute) Hr.
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->]. by iFrame.
  Qed.

  Local Notation grown w x h xs := (edit w x h (xs ++ [x])).
  Local Notation capacity w x xs := (admit_size profile w x (S (length xs))).

  Lemma wp_receiver client api append p x w h xs :
    subclass cfg w x h xs ->
    fntbl_entry client (impl_client_length api) -∗ forward api -∗
    installed append -∗ self_spec append -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      if capacity w x xs then ⌜val_to_Z v ssize_t = Some 7⌝ ∗ runtime (grown w x h xs) None
      else ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗ runtime w (Some (memory cfg)) }}.
  Proof.
    iIntros (Hsub) "Hfn Hapi Hslot Happend Hp Hw".
    have Hdone := size_at cfg profile maximum report_seven ObjectSize w x h xs Hsub
      ltac:(discriminate).
    iPoseProof (selected api append p x w h xs _ _ Hsub Hdone
      with "Hapi Hslot Happend Hp Hw") as "H".
    iApply (wp_client_length with "Hfn"). iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(%Hv & -> & $ & Hw)".
    by destruct (capacity w x xs); iFrame.
  Qed.

  Lemma wp_current_count client api append direct p x w h xs :
    subclass cfg w x h xs -> capacity w x xs = true ->
    Z.of_nat (S (length xs)) <= maximum ->
    fntbl_entry client (impl_client_list_size_after_len direct api) -∗ forward api -∗
    installed append -∗ self_spec append -∗
    container_size_spec (sizes cfg maximum) runtime receiver ListItems direct -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat (S (length xs)))⌝ ∗
      receiver p x ∗ runtime (grown w x h xs) None }}.
  Proof.
    iIntros (Hsub Hgrow Hfit) "Hfn Hapi Hslot Happend #Hdirect Hp Hw".
    have Hdone := size_at cfg profile maximum report_seven ObjectSize w x h xs Hsub
      ltac:(discriminate). rewrite Hgrow in Hdone.
    have Hrow := public_contents (operations cfg) _ _ _ _ _ (GraphList.changed w x h (xs ++ [x])).
    have Hlen : length (xs ++ [x]) = S (length xs) by rewrite length_app /=; lia.
    destruct (sizes_complete cfg maximum ListPayload (grown w x h xs) x (xs ++ [x])
      Hrow ltac:(by rewrite Hlen)) as (n & Hn & Hactual).
    rewrite Hlen in Hactual. rewrite -Hactual.
    iApply (wp_client_list_size_after_len (E:=Id) with "Hfn").
    iPoseProof (selected api append p x w h xs _ _ Hsub Hdone
      with "Hapi Hslot Happend Hp Hw") as "H".
    iApply (run_wand (size_binding api) with "H"). iIntros (out) "(-> & Hp & Hw)".
    by iApply ("Hdirect" $! p x _ n with "[//] Hp Hw").
  Qed.

  (* A failed append skips the item operation entirely. No precondition
     on the getter or the third slot is needed in this case. *)
  Lemma wp_stopped client api append get p x w h xs :
    subclass cfg w x h xs -> capacity w x xs = false ->
    fntbl_entry client (impl_client_item_after_len get api) -∗ forward api -∗
    installed append -∗ self_spec append -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗
      receiver p x ∗ runtime w (Some (memory cfg)) }}.
  Proof.
    iIntros (Hsub Hfail) "Hfn Hapi Hslot Happend Hp Hw".
    have Hdone := size_at cfg profile maximum report_seven ObjectSize w x h xs Hsub
      ltac:(discriminate). rewrite Hfail in Hdone.
    iApply (wp_client_item_after_len (E:=Id) with "Hfn").
    iPoseProof (selected api append p x w h xs _ _ Hsub Hdone
      with "Hapi Hslot Happend Hp Hw") as "H".
    iApply (run_wand (size_binding api) with "H"). iIntros (out) "(-> & Hp & Hw)". by iFrame.
  Qed.

  Variable owned : loc -> Id -> iProp Σ.
  Variable live : state -> Id -> Prop.
  Variable address : state -> Id -> loc.
  Local Notation getter :=
    (array_read_spec (storage cfg) runtime receiver owned live address ListBorrow).
  Local Notation item x xs := (at_index (xs ++ [x]) 2).
  Local Notation result_of x xs := (tuple_answer (index_id (GraphListEdit.missing profile)) (item x xs)).

  Lemma wp_third client api append get p x w h xs :
    subclass cfg w x h xs -> capacity w x xs = true ->
    fntbl_entry client (impl_client_item_after_len get api) -∗ forward api -∗
    installed append -∗ self_spec append -∗ getter get -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ⌜borrowed live address (grown w x h xs) (item x xs) v⌝ ∗
      runtime (grown w x h xs) (pending (result_of x xs)) }}.
  Proof.
    iIntros (Hsub Hgrow) "Hfn Hapi Hslot Happend #Hget Hp Hw".
    have Hdone := size_at cfg profile maximum report_seven ObjectSize w x h xs Hsub
      ltac:(discriminate). rewrite Hgrow in Hdone.
    have Hrow := public_contents (operations cfg) _ _ _ _ _ (GraphList.changed w x h (xs ++ [x])).
    iApply (wp_client_item_after_len (E:=Id) with "Hfn").
    iPoseProof (selected api append p x w h xs _ _ Hsub Hdone
      with "Hapi Hslot Happend Hp Hw") as "H".
    iApply (run_wand (size_binding api) with "H"). iIntros (out) "(-> & Hp & Hw)".
    iPoseProof ("Hget" $! p (i2v 2 ssize_t) (xs ++ [x]) x (grown w x h xs) 2
      with "[] [] Hp Hw") as "H"; [done|done|].
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hr) "H".
    apply (GraphIndex.read_exact cfg (GraphListEdit.missing profile)) in Hr as [-> ->].
    by destruct (item x xs); iDestruct "H" as "($ & _ & $)".
  Qed.

  (* A release during PyErr_Clear can reenter. The next append starts
     in that returned state and can observe a different row. *)
  Lemma wp_retry client api append get clear (release : Id -> state -> state -> Prop) p x w h xs :
    subclass cfg w x h xs -> capacity w x xs = true -> item x xs = None ->
    (∀ mid, release (index_id (GraphListEdit.missing profile)) (grown w x h xs) mid ->
       ∃ next ys, subclass cfg mid x next ys ∧ capacity mid x ys = true) ->
    fntbl_entry client (impl_client_item_after_len get api) -∗ forward api -∗
    installed append -∗ self_spec append -∗ getter get -∗ clear_spec runtime release clear -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val clear) [] {{ _, WP call_ptr client p {{ u,
        receiver p x ∗ ∃ mid next ys,
          ⌜release (index_id (GraphListEdit.missing profile)) (grown w x h xs) mid⌝ ∗
          ⌜subclass cfg mid x next ys⌝ ∗
          ⌜borrowed live address (grown mid x next ys) (item x ys) u⌝ ∗
          runtime (grown mid x next ys) (pending (result_of x ys)) }} }} }}.
  Proof.
    iIntros (Hsub Hgrow Hmiss Hvalid) "#Hfn #Hapi #Hslot #Happend #Hget #Hclear Hp Hw".
    iPoseProof (wp_third client api append get p x w h xs Hsub Hgrow
      with "Hfn Hapi Hslot Happend Hget Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hp & %Hv & Hw)".
    rewrite Hmiss in Hv. iSplit; first done.
    iEval (rewrite Hmiss) in "Hw".
    iApply (wp_wand with "(Hclear Hw)"). iIntros (_) "H".
    iDestruct "H" as (mid Hrelease) "Hw".
    destruct (Hvalid mid Hrelease) as (next & ys & Hrow & Hagree).
    iPoseProof (wp_third client api append get p x mid next ys Hrow Hagree
      with "Hfn Hapi Hslot Happend Hget Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (u) "[$ H]".
    iExists mid,next,ys. by iFrame.
  Qed.
End Slot.

Local Open Scope nat_scope.

Section Retry.
  Context `{!refinedcG Σ}.
  Local Notation state := (queue_state nat).
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable live : state -> nat -> Prop.
  Variable address : state -> nat -> loc.
  Variable slots : size_slot -> loc.
  Variable missing : loc.
  Local Notation sq := (AppendLength.callbacks config profile maximum report_seven).
  Local Notation route := (GraphSize.lookup config maximum sq SignedScript.available ObjectSize).
  Local Notation plain := (λ (_ : nat) (w after : state), after = w).

  (* In the deferred-release profile the second call borrows the
     receiver itself. No second external reference is transferred. *)
  Lemma wp_retry_alias client api append get clear p :
    fntbl_entry client (impl_client_item_after_len get api) -∗
    forwards_to_handler runtime receiver route (λ s, size_binding (slots s))
      (size_binding missing) (size_binding api) -∗
    fntbl_entry (slots SequenceMethod) (impl_client_append_box_length append) -∗
    self_spec config profile runtime receiver append -∗
    array_read_spec (storage config) runtime receiver owned live address ListBorrow get -∗
    clear_spec runtime plain clear -∗ receiver p 8 -∗ runtime one None -∗
    WP call_ptr client p {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗
      WP Call (Val clear) [] {{ _, WP call_ptr client p {{ u,
        receiver p 8 ∗ ⌜borrowed live address three (Some 8) u⌝ ∗ runtime three None }} }} }}.
  Proof.
    iIntros "Hfn Hapi Hslot Happend Hget Hclear Hp Hw".
    iPoseProof (wp_retry config profile runtime receiver slots missing owned live address
      client api append get clear plain p 8 one derived [5]
      with "Hfn Hapi Hslot Happend Hget Hclear Hp Hw") as "H".
    - split; [done|discriminate].
    - done.
    - done.
    - intros mid ->. exists derived,[5;8]. split; last done. split; [done|discriminate].
    - iApply (wp_wand with "H"). iIntros (v) "[$ H]".
      iApply (wp_wand with "H"). iIntros (_) "H".
      iApply (wp_wand with "H"). iIntros (u) "[$ H]".
      iDestruct "H" as (mid next ys -> Hrow) "H".
      have Ht := proj2 (target_exact _ _ _ _) (proj1 Hrow).
      have Htwo : target two 8 = Some (derived,[5;8]) by done.
      change (target two 8 = Some (next,ys)) in Ht.
      rewrite Htwo in Ht. by injection Ht as <- <-.
  Qed.
End Retry.
