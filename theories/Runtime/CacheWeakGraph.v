From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Effects Modules Weakrefs WeakStorage
  ImportCache CacheBorrow WeakHandoff.

Section Stored.
  Context `{Countable Id} {E : Type}.
  Variable hooks : weak_hooks Id E.
  Implicit Types (w made seen : weak_world Id) (ref obj : Id).

  Context {P : Type}.
  Variable m : cache (weak_world Id) Id P E.
  Hypothesis Hmodel : weak_ops m = stored_weak hooks.
  Local Notation drop x := (release_value (module_ops m) x None).

  (* The release service can change the target, its fields and other
     objects. It must preserve the registry entry and the absence of
     a callback on the protected weak reference. *)
  Definition protects :=
    ∀ w made seen ref obj,
      make_weak (stored_weak hooks) WeakRef obj None w (Returned ref) made ->
      drop obj made seen -> bare_link made ref obj -> bare_link seen ref obj.

  Theorem tracks_stored : protects -> tracks m.
  Proof.
    intros Hsafe obj ref w seen (made & Hmake & Hdrop).
    rewrite Hmodel in Hmake *. exists (weak_target (weak_heap seen) obj).
    split.
    - exact (bare_view _ _ _ (Hsafe _ _ _ _ _ Hmake Hdrop (link_created hooks _ _ _ _ Hmake))).
    - unfold weak_target. by destruct (weak_heap seen !! obj) as [[d|]|]; auto.
  Qed.

  (* These two constructors witness the selected execution. They do
     not assume deterministic allocation or rule out other outcomes. *)
  Theorem transfer_hit w made seen ref obj x closed after :
    transfer hooks w made seen ref obj (Some x) ->
    drop obj made seen -> drop ref seen closed -> drop x closed after ->
    borrow_module m obj w (Returned x) after.
  Proof.
    intros Hs Htarget Hr Hx.
    have [Heq _] := transfer_live hooks _ _ _ _ _ _ Hs. subst obj.
    destruct Hs as [Hmake [Hb Hread]]. rewrite /borrow_module Hmodel.
    exists (Returned ref),seen. split; first by exists made.
    exists (Returned (Some x)),closed. split; first by exists seen.
    split; first done. by exists closed.
  Qed.

  Theorem transfer_miss w made seen ref obj closed e after :
    transfer hooks w made seen ref obj None ->
    drop obj made seen -> drop ref seen closed -> unretained m closed e after ->
    borrow_module m obj w (Raised e) after.
  Proof.
    intros [Hmake [Hb Hread]] Htarget Hr He. rewrite /borrow_module Hmodel.
    exists (Returned ref),seen. split; first by exists made.
    exists (Returned None),closed. split; first by exists seen.
    by exists e.
  Qed.
End Stored.
