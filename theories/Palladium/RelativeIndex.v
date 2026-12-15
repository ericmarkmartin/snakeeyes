From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences ListPop
  CallbackRefinement GuardedAction.

(* Relative indices are resolved against the current published array.
   The effective __len__ slot may report a completely different value. *)
Section Relative.
  Context `{Countable Id}.
  Local Notation world := (sequence_state Id).

  Definition published_row header family items x (w : world) :=
    payloads (storage w) !! x = Some (header,Published family items).

  Definition relative_action {A} (op : Z -> runtime_action world Id A) n
      x (w : world) out after :=
    match payloads (storage w) !! x with
    | Some (_, Published _ items) => op (pop_index (length items) n) x w out after
    | _ => False
    end.

  Lemma relative_exact {A} (op : Z -> runtime_action world Id A) n header family items x w :
    published_row header family items x w ->
    ∀ out after, relative_action op n x w out after <->
      op (pop_index (length items) n) x w out after.
  Proof. rewrite /published_row /relative_action. by intros ->. Qed.

  Lemma relative_implements {A} (op : Z -> runtime_action world Id A) n header family items :
    implements_action (action_on (published_row header family items)
        (op (pop_index (length items) n)))
      (relative_action op n).
  Proof. apply agrees_on. intros x w. apply relative_exact. Qed.

  Definition relative_model limit fault fail : runtime_model world Id length_slot Z :=
    let m := sequence_model limit fault in
    RuntimeModel limit effective_slot (missing_length m) (invoke_length m)
      (relative_action (λ i, erase_action fault fail (cut_one i)))
      (relative_action (item_action fault)) (exception_instance m).
End Relative.
