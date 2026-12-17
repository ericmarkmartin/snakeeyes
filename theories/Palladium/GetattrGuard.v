From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Interop Lookup BuiltinGetattr.
From SnakeEyes.Palladium Require Import Expression FrameSteps.

(* The guard sees an already evaluated callable and arguments. It
   never decides from the spelling of a global. Its evidence is about
   the current invocation world, after every argument has run. *)
Module Getattr.
  Section Guard.
    Context {W Id : Type}.
    Variable strings : text_model W Id Id.
    Variable known : W -> Id -> bool.
    Variable api : expression_runtime W Id.

    Definition candidate f (xs : list Id) w :=
      match xs with
      | [x;name] =>
          if known w f then
            match payload strings w name with Some _ => Some (x,name) | None => None end
          else None
      | _ => None
      end.

    Definition dispatch f xs w :=
      match candidate f xs w with
      | Some (x,n) => lookup_field api x n w
      | None => call_object api f xs w
      end.
    Definition specialize := replace_calls api dispatch.

    Lemma hit f xs w x n :
      candidate f xs w = Some (x,n) <->
      xs = [x;n] ∧ known w f = true ∧ is_Some (payload strings w n).
    Proof.
      unfold candidate. split.
      - destruct xs as [|y [|key [|d rest]]]; try discriminate.
        destruct (known w f) eqn:H; last done.
        destruct (payload strings w key) as [text|] eqn:Hkey; last done.
        intros [= -> ->]. split; first done. split; first done. by exists text.
      - intros (-> & -> & key & Hkey). by rewrite Hkey.
    Qed.

    Lemma fallback f xs w :
      candidate f xs w = None ->
      call_object specialize f xs w = call_object api f xs w.
    Proof. intros H. by rewrite /specialize /replace_calls /= /dispatch H. Qed.

    Lemma default_deferred f x n d w :
      call_object specialize f [x;n;d] w = call_object api f [x;n;d] w.
    Proof. done. Qed.

    Variable model : lookup_model W Id Id.
    Variable bad_arity : list Id -> W -> Id -> W -> Prop.

    Record evidence := Evidence {
      identified : ∀ w f, known w f = true -> ∀ xs out t,
        call_object api f xs w out t <-> builtin_getattr model bad_arity xs w out t;
      text_lookup : ∀ w x n key, payload strings w n = Some key -> ∀ out t,
        get model Attribute x n w out t <-> lookup_field api x n w out t
    }.

    Lemma specialized_pair f x n w out t :
      evidence -> known w f = true -> is_Some (payload strings w n) ->
      (call_object api f [x;n] w out t <-> lookup_field api x n w out t).
    Proof.
      intros H Hf [key Hn]. rewrite (identified H w f Hf).
      exact (text_lookup H w x n key Hn out t).
    Qed.

    Theorem same_call f xs w out t :
      evidence ->
      (call_object specialize f xs w out t <-> call_object api f xs w out t).
    Proof.
      intros H. change (dispatch f xs w out t <-> call_object api f xs w out t).
      unfold dispatch. destruct (candidate f xs w) as [[x n]|] eqn:Hs; last done.
      apply hit in Hs as (-> & Hf & Hname). symmetry. by apply specialized_pair.
    Qed.
  End Guard.
End Getattr.
