From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Lookup ProxyLookup.

(* The ordinary exact-dictionary slot and the direct optional API share
   the same probe. Only the ordinary slot needs to construct a KeyError
   on an absent result. Callback exceptions pass through both operations. *)
Section Required.
  Context {W O E : Type}.
  Variable tables : dict_model W O E.
  Variable miss : O -> O -> W -> E -> W -> Prop.

  Definition require_value x k (item : option O) : effect W O E :=
    match item with Some value => succeed value | None => reject (miss x k) end.
  Definition required x k := chain (lookup_value tables x k) (require_value x k).

  Lemma required_hit w x k v after :
    effect_at (lookup_value tables x k) w (Returned (Some v)) after ->
    effect_at (required x k) w (Returned v) after.
  Proof. intros Hraw. eapply chain_success_at; first exact Hraw. by intros. Qed.

  Lemma required_absent w x k mid e after :
    effect_at (lookup_value tables x k) w (Returned None) mid ->
    (forall r last, miss x k mid r last <-> r = e /\ last = after) ->
    effect_at (required x k) w (Raised e) after.
  Proof.
    intros Hraw Hmiss. eapply chain_success_at; first exact Hraw.
    intros out final. split.
    - intros (r & -> & Hfault). by apply Hmiss in Hfault as [-> ->].
    - intros [-> ->]. exists e. split; first done. by apply Hmiss.
  Qed.

  Lemma required_error w x k e after :
    effect_at (lookup_value tables x k) w (Raised e) after ->
    effect_at (required x k) w (Raised e) after.
  Proof. by apply chain_error_at. Qed.

  Variable exact : W -> O -> bool.
  Variable other : lookup_model W O E.

  Definition items : lookup_model W O E := {|
    get := fun kind x k w => match kind with
      | Item => (if exact w x then required else get other Item) x k w
      | Attribute => get other Attribute x k w
      end;
    direct_lookup := fun kind w x => match kind with
      | Item => if exact w x then Some (fun k => lookup_value tables x k w) else None
      | Attribute => direct_lookup other Attribute w x
      end;
    is_missing := is_missing other;
    clear_missing := clear_missing other;
    discard_value := discard_value other;
    report := report other
  |}.

  Lemma exact_get w x k :
    exact w x = true -> get items Item x k w = required x k w.
  Proof. intros Hx. by rewrite /= Hx. Qed.

  Lemma direct_slot w x :
    exact w x = true -> dictionary_route items tables w x.
  Proof. intros Hx. by rewrite /dictionary_route /= Hx. Qed.

  Variable target : W -> O -> option O.
  Local Notation model := (forwarded target items).

  (* The same failed callback at the same source world suffices to
     predict both outcomes. The proxy's outer filter performs cleanup. *)
  Lemma callback_key_error w x y k e mid final :
    target w x = Some y -> target w y = None -> exact w y = true ->
    effect_at (lookup_value tables y k) w (Raised e) mid ->
    is_missing other Item e = true ->
    (forall after, clear_missing other e mid after <-> after = final) ->
    effect_at (optional_lookup model Item y k) w (Raised e) mid /\
    effect_at (optional_lookup model Item x k) w (Returned None) final.
  Proof.
    intros Hx Hy Hexact Hraw Hmatch Hclear.
    apply (callback_error target items tables w x y k e mid final Hx Hy
      (direct_slot _ _ Hexact) Hraw); try done.
    intros r last. rewrite (exact_get _ _ _ Hexact). by apply (required_error _ _ _ _ _ Hraw).
  Qed.
End Required.
