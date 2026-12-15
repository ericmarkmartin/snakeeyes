From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage Slices.
From SnakeEyes.Palladium Require Import Sequences ListEdits.

(* Raw list operations accept a snapshot of any published list or
   tuple. Bounds use Runtime.Slices' payload convention, including
   clipping a negative bound to zero. No mapping slot is invoked. *)
Inductive transfer (A : Type) :=
  | ExtendFrom (source : A)
  | AssignSlice (start stop : Z) (source : option A).
Arguments ExtendFrom {A} _.
Arguments AssignSlice {A} _ _ _.

Section Transfer.
  Context {A : Type}.
  Implicit Types (op : transfer A).

  Definition transfer_source op :=
    match op with ExtendFrom a => Some a | AssignSlice _ _ source => source end.

  Definition transfer_start op count :=
    match op with
    | ExtendFrom _ => count
    | AssignSlice lo _ _ => Nat.min count (Z.to_nat lo)
    end.

  Definition transfer_stop op count :=
    match op with
    | ExtendFrom _ => count
    | AssignSlice _ hi _ => Nat.max (transfer_start op count) (Nat.min count (Z.to_nat hi))
    end.

  Lemma transfer_bounds op count :
    transfer_start op count ≤ transfer_stop op count ≤ count.
  Proof. destruct op; simpl; lia. Qed.

  Definition transfer_count op count n :=
    transfer_start op count + n + (count - transfer_stop op count).

  Context {Id : Type}.
  Implicit Types (items values : list Id).

  Definition transfer_items op items values :=
    match op with ExtendFrom _ => items ++ values | AssignSlice i j _ => splice items i j values end.

  Definition removed_items op items : list Id :=
    match op with ExtendFrom _ => [] | AssignSlice i j _ => segment items i j end.

  Lemma transfer_parts op items values :
    transfer_items op items values =
    take (transfer_start op (length items)) items ++ values ++ drop (transfer_stop op (length items)) items.
  Proof.
    destruct op; last done. simpl. by rewrite take_ge // drop_ge // app_nil_r.
  Qed.

  Lemma transfer_length op items values :
    length (transfer_items op items values) = transfer_count op (length items) (length values).
  Proof.
    have Hbounds := transfer_bounds op (length items).
    rewrite transfer_parts !length_app length_take length_drop /transfer_count. lia.
  Qed.
End Transfer.

Section Action.
  Context {A : Type} `{Countable Id}.
  Variable resolve : A -> Id.
  Implicit Types (op : transfer A) (w : sequence_state Id) (items values : list Id).

  Definition transfer_input op w values :=
    match transfer_source op with
    | Some a => ∃ header family, payloads (storage w) !! resolve a =
        Some (header,Published family values)
    | None => values = []
    end.

  Lemma transfer_snapshot op w items values :
    transfer_input op w items -> transfer_input op w values -> items = values.
  Proof.
    rewrite /transfer_input. destruct (transfer_source op); last by intros -> ->.
    intros (h & k & H1) (h' & k' & H2). congruence.
  Qed.

  Definition transfer_action op x w (out : api_result unit Id) after :=
    ∃ header items values,
      payloads (storage w) !! x = Some (header,Published ListPayload items) ∧
      transfer_input op w values ∧ out = Returned tt ∧
      after = edit_state w x header (transfer_items op items values).

  Lemma transfer_exact op x w header items values out after :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    transfer_input op w values ->
    (transfer_action op x w out after <->
      out = Returned tt ∧ after = edit_state w x header (transfer_items op items values)).
  Proof.
    intros Hrow Hvalues. split.
    - intros (h & xs & ys & Hx & Hy & Hout & Hafter).
      rewrite Hrow in Hx. injection Hx as <- <-.
      by rewrite (transfer_snapshot _ _ _ _ Hy Hvalues) in Hafter.
    - intros [-> ->]. by exists header, items, values.
  Qed.
End Action.
