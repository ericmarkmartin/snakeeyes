From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts.

(* A direct-slot profile for exact built-in lists and tuples. Delegate
   other operand types, including subclasses, to the underlying model. *)
Inductive product_placement (Id : Type) :=
| AllocateProduct
| ReturnTuple (alias : Id)
| UpdateList.
Arguments AllocateProduct {Id}.
Arguments ReturnTuple {Id} _.
Arguments UpdateList {Id}.

Section Products.
  Context `{Countable Id} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable limit : Z.
  Variable empty_tuple : Id.
  Variable other : sequence_ops (sequence_world Id) Id E.
  Implicit Types (w : sequence_world Id) (header : sequence_header Id)
    (items : list Id) (x y : Id) (k : array_kind) (arg : operand Id).

  Definition exact_family w x :=
    match payloads w !! x with
    | Some (h, Published family _) =>
        if bool_decide (sequence_class h = family_class effects family) then Some family else None
    | _ => None
    end.

  Definition exact_values w k x items :=
    exists header, payloads w !! x = Some (header, Published k items) /\
      sequence_class header = family_class effects k.

  Lemma exact_identifies w k x items :
    exact_values w k x items -> exact_family w x = Some k /\ stored w k x items.
  Proof.
    intros (h & Hx & Hcls). split; last by exists h.
    by rewrite /exact_family Hx bool_decide_true.
  Qed.

  Definition product_family w x arg :=
    match arg with
    | RepeatBy _ => exact_family w x
    | ConcatWith y =>
        match exact_family w x, exact_family w y with
        | Some ListPayload, Some ListPayload => Some ListPayload
        | Some TuplePayload, Some TuplePayload => Some TuplePayload
        | _, _ => None
        end
    end.

  Lemma product_receiver w k x arg :
    product_family w x arg = Some k -> exact_family w x = Some k.
  Proof.
    rewrite /product_family. destruct arg as [y|n]; last done.
    by destruct (exact_family w x) as [[]|], (exact_family w y) as [[]|].
  Qed.

  Definition empty_input w k x :=
    match storage_contents k w x with Some [] => true | _ => false end.

  Lemma empty_stored w k x items :
    stored w k x items -> empty_input w k x = match items with [] => true | _ => false end.
  Proof.
    intros Hx. have Hcontents := stored_contents effects _ _ _ _ Hx.
    change (storage_contents k w x = Some items) in Hcontents.
    by rewrite /empty_input Hcontents.
  Qed.

  Definition place_product k how x arg w :=
    match k, how with
    | ListPayload, Ordinary => AllocateProduct
    | ListPayload, InPlace => UpdateList
    | TuplePayload, _ =>
        match arg with
        | RepeatBy n =>
            if empty_input w TuplePayload x || (n =? 1)%Z then ReturnTuple x
            else if (n <=? 0)%Z then ReturnTuple empty_tuple else AllocateProduct
        | ConcatWith y =>
            if empty_input w TuplePayload x then ReturnTuple y
            else if empty_input w TuplePayload y then ReturnTuple x else AllocateProduct
        end
    end.

  Definition needs_space (place : product_placement Id) x arg w :=
    match place with
    | AllocateProduct => true
    | ReturnTuple _ => false
    | UpdateList =>
        match arg with
        | RepeatBy n => (1 <? n)%Z && negb (empty_input w ListPayload x)
        | ConcatWith y => negb (empty_input w ListPayload y)
        end
    end.

  Definition product_call k how x arg : effect (sequence_world Id) Id E :=
    λ w out after, exists items, combined w k x arg items /\
      let place := place_product k how x arg w in
      let reserve := needs_space place x arg w in
      match out with
      | Returned y =>
          (reserve = true -> (Z.of_nat (length items) <= limit)%Z) /\
          match place with
          | AllocateProduct => copy_product effects k x arg w y after
          | ReturnTuple alias => y = alias /\ after = w /\ stored w TuplePayload alias items
          | UpdateList => y = x /\ inplace_product effects x arg w after
          end
      | Raised e => reserve = true /\ on_build_error effects AllocationFailed w e after
      end.

  Definition direct_product k how :=
    match k with ListPayload => how | TuplePayload => Ordinary end.

  Definition product_ops : sequence_ops (sequence_world Id) Id E := {|
    has_slot := λ how concat w x, match exact_family w x with
      | Some ListPayload => true
      | Some TuplePayload => match how with Ordinary => true | InPlace => false end
      | None => has_slot other how concat w x
      end;
    features := features other;
    apply_sequence := λ path x arg w, match path, product_family w x arg with
      | Direct how, Some k => product_call k how x arg w
      | _, _ => apply_sequence other path x arg w
      end;
    exact := exact other;
    acquire := acquire other;
    type_error := type_error other;
    replace_error := replace_error other;
    to_list_and_release := to_list_and_release other
  |}.

  Lemma direct_product_path w k how x arg :
    exact_family w x = Some k ->
    select_path product_ops how x arg w = Direct (direct_product k how).
  Proof.
    intros Hx. destruct k, how; by rewrite /select_path /= Hx.
  Qed.

  Lemma dispatch_product w k how x arg out after :
    product_family w x arg = Some k ->
    combine_sequence product_ops how x arg w out after <->
    product_call k (direct_product k how) x arg w out after.
  Proof.
    intros Hfamily. rewrite /combine_sequence
      (direct_product_path _ _ _ _ _ (product_receiver _ _ _ _ Hfamily)) /= Hfamily.
    destruct out; naive_solver.
  Qed.

  Lemma placement_kind k how x arg w :
    match place_product k (direct_product k how) x arg w with
    | ReturnTuple _ => k = TuplePayload
    | UpdateList => k = ListPayload /\ how = InPlace
    | AllocateProduct => True
    end.
  Proof.
    destruct k; [by destruct how|]. destruct arg as [y|n].
    - simpl. by destruct (empty_input w TuplePayload x), (empty_input w TuplePayload y).
    - simpl. by destruct (empty_input w TuplePayload x || (n =? 1)%Z), (n <=? 0)%Z.
  Qed.

  Lemma returned_content w k how x arg items y after :
    product_family w x arg = Some k -> combined w k x arg items ->
    (match k, how, arg with ListPayload, InPlace, RepeatBy n => (0 < n)%Z | _, _, _ => True end) ->
    combine_sequence product_ops how x arg w (Returned y) after ->
    stored after k y items.
  Proof.
    intros Hfamily Hitems Hstable Hcall. apply (dispatch_product _ _ _ _ _ _ _ Hfamily) in Hcall.
    destruct Hcall as (result & Hin & _ & Hresult).
    rewrite (combined_unique _ _ _ _ _ _ Hitems Hin).
    have Hkind := placement_kind k how x arg w.
    destruct (place_product k (direct_product k how) x arg w) as [|alias|].
    - apply copy_result in Hresult as (ys & Hys & Hstored).
      by rewrite (combined_unique _ _ _ _ _ _ Hin Hys).
    - subst k. by destruct Hresult as (-> & -> & Hstored).
    - destruct Hkind as [-> ->]. destruct Hresult as [-> Hupdate].
      eapply inplace_visible; eassumption.
  Qed.

  Lemma shared_result w k how x arg items alias out after :
    product_family w x arg = Some k -> combined w k x arg items ->
    place_product k (direct_product k how) x arg w = ReturnTuple alias ->
    stored w TuplePayload alias items ->
    combine_sequence product_ops how x arg w out after <-> out = Returned alias /\ after = w.
  Proof.
    intros Hfamily Hitems Hplace Hstored.
    rewrite (dispatch_product _ _ _ _ _ _ _ Hfamily) /product_call Hplace.
    split.
    - intros (values & _ & Hresult). destruct out as [obj|e].
      + by destruct Hresult as (_ & -> & -> & _).
      + destruct Hresult as [Hbad _]. discriminate.
    - intros [-> ->]. exists items. split; first done. split; last done. discriminate.
  Qed.

  Lemma tuple_once w how x items out after :
    exact_values w TuplePayload x items ->
    combine_sequence product_ops how x (RepeatBy 1) w out after <->
      out = Returned x /\ after = w.
  Proof.
    intros Hx. destruct (exact_identifies _ _ _ _ Hx) as [Hfamily Hstored].
    apply (shared_result _ TuplePayload _ _ _ items); try done.
    - exists items. split; first done. by rewrite /repeat_items /= app_nil_r.
    - simpl. by destruct (empty_input w TuplePayload x).
  Qed.

  Lemma tuple_concat_left_empty w how x y items out after :
    exact_values w TuplePayload x [] -> exact_values w TuplePayload y items ->
    combine_sequence product_ops how x (ConcatWith y) w out after <->
      out = Returned y /\ after = w.
  Proof.
    intros Hx Hy. destruct (exact_identifies _ _ _ _ Hx) as [Hfamily Hempty].
    destruct (exact_identifies _ _ _ _ Hy) as [Hother Hstored].
    apply (shared_result _ TuplePayload _ _ _ items); try done.
    - by rewrite /product_family Hfamily Hother.
    - exists []. split; first done. by exists items.
    - by rewrite /= (empty_stored _ _ _ _ Hempty).
  Qed.

  Lemma repeat_clear w x header items n out after :
    (n <= 0)%Z -> payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    combine_sequence product_ops InPlace x (RepeatBy n) w out after <->
      out = Returned x /\
      drain_items effects (rev items) (put_payload w x header (Published ListPayload [])) after.
  Proof.
    intros Hn Hrow Hcls.
    have Hfamily : product_family w x (RepeatBy n) = Some ListPayload.
    { by rewrite /product_family /exact_family Hrow bool_decide_true. }
    rewrite (dispatch_product _ _ _ _ _ _ _ Hfamily).
    have Hspace : needs_space UpdateList x (RepeatBy n) w = false.
    { simpl. rewrite (proj2 (Z.ltb_ge _ _)); [lia|done]. }
    split.
    - intros (values & _ & Hresult). destruct out as [obj|e].
      + destruct Hresult as (_ & -> & Hchange). split; first done.
        by apply (inplace_clear effects _ _ _ _ _ _ Hn Hrow).
      + destruct Hresult as [Hbad _]. rewrite Hspace in Hbad. discriminate.
    - intros [-> Hdrop]. exists []. split.
      + exists items. split; first by exists header. by rewrite negative_repeat.
      + split; first by rewrite Hspace. split; first done.
        by apply (inplace_clear effects _ _ _ _ _ _ Hn Hrow).
  Qed.

  Lemma overflow_product w k how x arg items out after :
    product_family w x arg = Some k -> combined w k x arg items ->
    needs_space (place_product k (direct_product k how) x arg w) x arg w = true ->
    (limit < Z.of_nat (length items))%Z ->
    combine_sequence product_ops how x arg w out after <->
    exists e, out = Raised e /\ on_build_error effects AllocationFailed w e after.
  Proof.
    intros Hfamily Hitems Hspace Hlarge.
    rewrite (dispatch_product _ _ _ _ _ _ _ Hfamily). split.
    - intros (result & Hin & Hrun). destruct out as [y|e].
      + destruct Hrun as [Hfits _]. specialize (Hfits Hspace).
        rewrite (combined_unique _ _ _ _ _ _ Hin Hitems) in Hfits. lia.
      + exists e. by destruct Hrun.
    - intros (e & -> & Herror). by exists items.
  Qed.
End Products.
