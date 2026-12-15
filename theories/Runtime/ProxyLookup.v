From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Lookup FilteredLookup.

(* Mapping proxy subscripting asks the source for an ordinary item.
   Optional lookup classifies raised KeyError at the outer receiver.
   An exact dictionary's direct optional entry is not inherited. *)
Section Proxy.
  Context {W O E : Type}.
  Variable target : W -> O -> option O.
  Variable inner : lookup_model W O E.

  Definition source w x := match target w x with Some y => y | None => x end.

  Definition forwarded : lookup_model W O E := {|
    get := fun kind x k w => match kind with
      | Item => get inner Item (source w x) k w
      | Attribute => get inner Attribute x k w
      end;
    direct_lookup := fun kind w x => match kind with
      | Item => match target w x with
        | Some _ => None
        | None => direct_lookup inner Item w x
        end
      | Attribute => direct_lookup inner Attribute w x
      end;
    is_missing := is_missing inner;
    clear_missing := clear_missing inner;
    discard_value := discard_value inner;
    report := report inner
  |}.

  Lemma forward_get w x y k :
    target w x = Some y -> get forwarded Item x k w = get inner Item y k w.
  Proof. intros Hx. by rewrite /= /source Hx. Qed.

  Lemma forward_slot w x y :
    target w x = Some y -> direct_lookup forwarded Item w x = None.
  Proof. intros Hx. by rewrite /= Hx. Qed.

  Lemma direct_unchanged w x :
    target w x = None -> direct_lookup forwarded Item w x = direct_lookup inner Item w x.
  Proof. intros Hx. by rewrite /= Hx. Qed.

  (* Look up the source only once. An effectful call may change the
     graph, its tables or the pending error. No target fact is assumed
     of the resulting world. *)
  Lemma forward_at w x y k out after :
    target w x = Some y -> effect_at (get inner Item y k) w out after ->
    effect_at (get forwarded Item x k) w out after.
  Proof. intros Hx Hrun r last. by rewrite (forward_get _ _ _ _ Hx). Qed.

  Lemma forward_hit w x y k v after :
    target w x = Some y -> effect_at (get inner Item y k) w (Returned v) after ->
    effect_at (optional_lookup forwarded Item x k) w (Returned (Some v)) after.
  Proof.
    intros Hx Hrun. apply optional_slot_found; first exact (forward_slot _ _ _ Hx).
    exact (forward_at _ _ _ _ _ _ Hx Hrun).
  Qed.

  Lemma forward_error w x y k e after :
    target w x = Some y -> effect_at (get inner Item y k) w (Raised e) after ->
    is_missing inner Item e = false ->
    effect_at (optional_lookup forwarded Item x k) w (Raised e) after.
  Proof.
    intros Hx Hrun Hother. apply optional_slot_error.
    - exact (forward_slot _ _ _ Hx).
    - exact (forward_at _ _ _ _ _ _ Hx Hrun).
    - exact Hother.
  Qed.

  Lemma forward_missing w x y k e mid final :
    target w x = Some y -> effect_at (get inner Item y k) w (Raised e) mid ->
    is_missing inner Item e = true ->
    (forall after, clear_missing inner e mid after <-> after = final) ->
    effect_at (optional_lookup forwarded Item x k) w (Returned None) final.
  Proof.
    intros Hx Hrun Hmiss Hclear. apply (optional_slot_missing _ _ _ _ _ e mid).
    - exact (forward_slot _ _ _ Hx).
    - exact (forward_at _ _ _ _ _ _ Hx Hrun).
    - exact Hmiss.
    - exact Hclear.
  Qed.

  (* A callback-raised KeyError is observable through the dictionary
     storage route but classified as absence through its proxy. *)
  Lemma callback_error (tables : dict_model W O E) w x y k e mid final :
    target w x = Some y -> target w y = None ->
    dictionary_route inner tables w y ->
    effect_at (lookup_value tables y k) w (Raised e) mid ->
    effect_at (get inner Item y k) w (Raised e) mid ->
    is_missing inner Item e = true ->
    (forall after, clear_missing inner e mid after <-> after = final) ->
    effect_at (optional_lookup forwarded Item y k) w (Raised e) mid /\
    effect_at (optional_lookup forwarded Item x k) w (Returned None) final.
  Proof.
    intros Hx Hy Hd Hraw Hget Hmatch Hclear. split.
    - have Hroute : dictionary_route forwarded tables w y.
      { by rewrite /dictionary_route (direct_unchanged _ _ Hy). }
      intros r last. by rewrite (exact_item _ _ _ _ _ Hroute).
    - exact (forward_missing _ _ _ _ _ _ _ Hx Hget Hmatch Hclear).
  Qed.
End Proxy.
