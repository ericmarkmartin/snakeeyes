From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Sequences.

(* List operations on published storage. Values are supplied by a
   captured argument. Replacements are raw, zero-based reads, while
   insertion uses the usual clipping rule. This profile has deferred
   deallocation and no user callbacks during an edit. *)
Inductive list_edit (A : Type) :=
  | AppendFrom (source : A)
  | InsertFrom (index : Z) (source : A)
  | ReplaceFrom (index : Z) (source : A)
  | ReverseAll.
Arguments AppendFrom {A} _.
Arguments InsertFrom {A} _ _.
Arguments ReplaceFrom {A} _ _.
Arguments ReverseAll {A}.

Section Edit.
  Context {A Id : Type}.
  Variable resolve : A -> Id.
  Implicit Types (items : list Id) (op : list_edit A).

  Definition edit_items op items :=
    match op with
    | AppendFrom a => Some (items ++ [resolve a])
    | InsertFrom n a => Some (insert_at items n (resolve a))
    | ReplaceFrom n a =>
        match at_index items n with
        | Some _ => Some (replace_at items n (resolve a))
        | None => None
        end
    | ReverseAll => Some (rev items)
    end.

  Definition edited_length op count :=
    match op with AppendFrom _ | InsertFrom _ _ => S count | _ => count end.

  Lemma edit_length op items changed :
    edit_items op items = Some changed ->
    length changed = edited_length op (length items).
  Proof.
    destruct op as [a|n a|n a|]; simpl.
    - intros [= <-]. rewrite length_app /=. lia.
    - intros [= <-]. rewrite /insert_at length_app length_firstn /= length_skipn. lia.
    - destruct (at_index items n) as [y|] eqn:Hindex; last discriminate.
      intros [= <-]. rewrite /at_index in Hindex. destruct (Z.ltb n 0); first discriminate.
      have Hlt : (Z.to_nat n < length items)%nat by apply nth_error_Some; congruence.
      rewrite /replace_at length_app length_firstn /= length_skipn. lia.
    - intros [= <-]. apply length_rev.
  Qed.
End Edit.

Section Operation.
  Context {A : Type} `{Countable Id}.
  Variable fault : Id.
  Variable resolve : A -> Id.

  Definition edit_state (w : sequence_state Id) x header items :=
    SequenceState (put_payload (storage w) x header (Published ListPayload items)) (slots w).

  Definition edit_action op x w (out : api_result unit Id) after :=
    ∃ header items, payloads (storage w) !! x = Some (header,Published ListPayload items) ∧
      match edit_items resolve op items with
      | Some updated => out = Returned tt ∧ after = edit_state w x header updated
      | None => out = Raised fault ∧ after = w
      end.

  Lemma edit_exact op x w header items out after :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    (edit_action op x w out after <->
      match edit_items resolve op items with
      | Some updated => out = Returned tt ∧ after = edit_state w x header updated
      | None => out = Raised fault ∧ after = w
      end).
  Proof.
    intros Hrow. split; last by intros Hout; exists header, items.
    intros (h & ys & Hrow' & Hresult). rewrite Hrow in Hrow'. by injection Hrow' as <- <-.
  Qed.
End Operation.
