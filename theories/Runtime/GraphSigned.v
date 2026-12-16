From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex GraphSlot.
Local Open Scope Z_scope.

Definition supports_slot (k : array_kind) (op : sequence_action) :=
  match k,op with ListPayload,_ | TuplePayload,Fetch => true | _,_ => false end.

Definition writing_slot {Id : Type} (v : option Id) :=
  match v with Some _ => Assign | None => Delete end.

Section Dispatch.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Local Notation state := (queue_state Id).
  Local Notation count := (length_value m).
  Local Notation table := (storage cfg).
  Local Notation visible := (view cfg).
  Local Notation observed_kind := (family cfg).
  Local Notation unsupported := (report cfg TypeFault).
  Local Notation too_large := (report cfg Overflow).
  Implicit Types (x y : Id) (w after : state) (k : array_kind) (v : option Id)
    (h : sequence_header Id) (xs : list Id) (i : Z) (op : sequence_action).

  Definition measured xs : api_result count Id :=
    match checked_count m xs with
    | Some n => Returned n
    | None => Raised too_large
    end.

  Lemma count_fits xs :
    Z.of_nat (length xs) <= m ->
    exists n, measured xs = Returned n /\ length_Z n = Z.of_nat (length xs).
  Proof.
    intros Hfits. rewrite /measured /checked_count. destruct (decide _); last lia.
    by eexists.
  Qed.

  Lemma count_overflow xs :
    m < Z.of_nat (length xs) -> measured xs = Raised too_large.
  Proof.
    intros Hbig. rewrite /measured /checked_count. destruct (decide _); [lia|done].
  Qed.

  Variable base : sequence_model state Id Id m.

  (* The signed API chooses a path from the initial slots. A negative
     index can run a length callback, so the item implementation is
     chosen separately in the world current after that callback. *)
  Definition model : sequence_model state Id Id m := {|
    has_seq_length w x :=
      match observed_kind w x with Some _ => true | None => has_seq_length base w x end;
    seq_length x w out after :=
      match visible w x with
      | Some (_,_,xs) => out = measured xs /\ after = w
      | None => seq_length base x w out after
      end;
    has_action op w x :=
      match observed_kind w x with Some k => supports_slot k op | None => has_action base op w x end;
    missing_action op x w e after :=
      match observed_kind w x with
      | Some _ => e = unsupported /\ after = w
      | None => missing_action base op x w e after
      end;
    read_item x i w out after :=
      match visible w x with
      | Some (_,_,xs) => array_read table xs w i out after
      | None => read_item base x i w out after
      end;
    write_item v x i w out after :=
      match visible w x with
      | Some (ListPayload,h,xs) => update cfg reserve w x h xs i v out after
      | Some (TuplePayload,_,_) => out = Raised unsupported /\ after = w
      | None => write_item base v x i w out after
      end
  |}.

  Local Notation call := (sequence_call (seq_length model) (has_seq_length model)
    (has_action model) (missing_action model)).
  Local Notation read := (sequence_read model).
  Local Notation write := (sequence_write model).

  Section Action.
    Context {A : Type}.
    Variable invoke : Id -> Z -> effect state A Id.

    Lemma signed_at op w x k h xs i out after :
      visible w x = Some (k,h,xs) -> supports_slot k op = true ->
      Z.of_nat (length xs) <= m ->
      call invoke op x w i out after <-> invoke x (tuple_index xs i) w out after.
    Proof.
      intros Hview Hslot Hlength.
      have Hkind := proj1 (observed cfg w x k h xs Hview).
      rewrite (index_exact model) /dispatch_index /index_path.
      cbn [model has_action has_seq_length]. rewrite Hkind Hslot /tuple_index.
      destruct (i <? 0); last done.
      destruct (count_fits xs Hlength) as (n & Hn & Hsize).
      cbn [andb index_body]. rewrite /chain. cbn [model seq_length].
      rewrite Hview Hn -Hsize. split.
      - by intros (r & mid & [-> ->] & Hrun).
      - intros Hrun. by exists (Returned n),w.
    Qed.

    Lemma negative_overflow op w x k h xs i :
      visible w x = Some (k,h,xs) -> supports_slot k op = true ->
      i < 0 -> m < Z.of_nat (length xs) ->
      effect_at (λ before, call invoke op x before i) w (Raised too_large) w.
    Proof.
      intros Hview Hslot Hi Hlength out after.
      have Hkind := proj1 (observed cfg w x k h xs Hview).
      rewrite (index_exact model) /dispatch_index /index_path.
      cbn [model has_action has_seq_length]. rewrite Hkind Hslot (proj2 (Z.ltb_lt i 0) Hi).
      cbn [andb index_body]. rewrite /chain. cbn [model seq_length].
      rewrite Hview (count_overflow _ Hlength). split.
      - by intros (r & mid & [-> ->] & Hrun).
      - intros Hrun. by exists (Raised too_large),w.
    Qed.
  End Action.

  Lemma fetch_at w x k h xs i :
    visible w x = Some (k,h,xs) -> Z.of_nat (length xs) <= m ->
    effect_at (λ before, read x before i) w
      (tuple_answer (index_id reserve) (at_index xs (tuple_index xs i))) w.
  Proof.
    intros Hview Hlen out after.
    have Hok : supports_slot k Fetch = true by destruct k.
    rewrite /sequence_read (signed_at _ _ _ _ _ _ _ _ _ _ Hview Hok Hlen).
    cbn [read_item model]. rewrite Hview. exact (read_exact cfg reserve xs w _ _ _).
  Qed.

  Lemma write_at w x h xs i v out after :
    visible w x = Some (ListPayload,h,xs) -> Z.of_nat (length xs) <= m ->
    write v x w i out after <-> update cfg reserve w x h xs (tuple_index xs i) v out after.
  Proof.
    intros Hview Hlen. rewrite /sequence_write.
    have Hok : supports_slot ListPayload (writing_slot v) = true by done.
    rewrite (signed_at _ _ _ _ _ _ _ _ _ _ Hview Hok Hlen).
    cbn [write_item model]. by rewrite Hview.
  Qed.

  Lemma immutable w x h xs i v :
    visible w x = Some (TuplePayload,h,xs) ->
    effect_at (λ before, write v x before i) w (Raised unsupported) w.
  Proof.
    intros Hview out after. have Hkind := proj1 (observed cfg w x TuplePayload h xs Hview).
    rewrite /sequence_write (index_exact model) /dispatch_index /index_path.
    cbn [model has_action]. rewrite Hkind.
    have Hnone : supports_slot TuplePayload (writing_slot v) = false by destruct v.
    rewrite /writing_slot in Hnone. rewrite Hnone. cbn [andb index_body].
    rewrite /reject. cbn [model missing_action]. rewrite Hkind.
    split; [by intros (e & -> & -> & ->)|by intros [-> ->]; exists unsupported].
  Qed.
End Dispatch.
