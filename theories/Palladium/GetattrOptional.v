From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Interop Lookup BuiltinGetattr.
From SnakeEyes.Palladium Require Import Expression FrameSteps GetattrGuard GetattrService.

(* Reuse the pair guard on evaluated operands. Specializing the
   triple also requires choosing the optional lookup route in the
   invocation world. The default may have changed that choice. *)
Module OptionalAttr.
  Section Dispatch.
    Context {W Id : Type}.
    Variable strings : text_model W Id Id.
    Variable known : W -> Id -> bool.
    Variable api : expression_runtime W Id.
    Variable model : lookup_model W Id Id.
    Local Notation missing := (is_missing model Attribute).
    Local Notation clear := (clear_missing model).
    Local Notation candidate := (Getattr.candidate strings known).
    Local Notation usual := (Getattr.dispatch strings known api).

    Definition filtered x n d : effect W Id Id := λ w r t,
      ∃ reply mid, lookup_field api x n w reply mid ∧
        AttrService.finish missing clear (Some d) reply mid r t.

    Definition unpack d (reply : api_result (option Id) Id) :=
      match reply with
      | Returned (Some y) => Returned y
      | Returned None => Returned d
      | Raised e => Raised e
      end.

    Definition route x n d : effect W Id Id := λ w,
      match direct_lookup model Attribute w x with
      | Some probe => λ r t, ∃ reply, probe n reply t ∧ r = unpack d reply
      | None => filtered x n d w
      end.

    Definition dispatch f xs w :=
      match xs with
      | [x;n;d] =>
          match candidate f [x;n] w with
          | Some _ => route x n d w
          | None => call_object api f xs w
          end
      | _ => usual f xs w
      end.
    Definition specialize := replace_calls api dispatch.

    Lemma triple_hit f x n d w :
      known w f = true -> is_Some (payload strings w n) ->
      call_object specialize f [x;n;d] w = route x n d w.
    Proof.
      intros Hf Hn. have H := proj2 (Getattr.hit strings known f [x;n] w x n)
        (conj eq_refl (conj Hf Hn)).
      cbn [call_object dispatch specialize replace_calls]. by rewrite H.
    Qed.

    Lemma fallback f x n d w :
      candidate f [x;n] w = None ->
      call_object specialize f [x;n;d] w = call_object api f [x;n;d] w.
    Proof. intros H. cbn [call_object dispatch specialize replace_calls]. by rewrite H. Qed.

    (* A direct miss does not install an error. A raised error from
       this primitive is already the final error from optional lookup. *)
    Lemma direct x n d w probe r t :
      direct_lookup model Attribute w x = Some probe ->
      (route x n d w r t <-> with_default model x n d w r t).
    Proof.
      intros Hprobe. unfold route, with_default, chain. rewrite /optional_lookup Hprobe.
      split.
      - intros (reply & Hrun & ->). exists reply,t. split; first done.
        by destruct reply as [[y|]|e].
      - intros (reply & mid & Hrun & Hfinish). exists reply.
        destruct reply as [[y|]|e]; by destruct Hfinish as [-> ->].
    Qed.

    Variable bad : list Id -> W -> Id -> W -> Prop.
    Hypothesis Hevidence : Getattr.evidence strings known api model bad.

    Lemma slot x n d w key r t :
      payload strings w n = Some key ->
      direct_lookup model Attribute w x = None ->
      (filtered x n d w r t <-> with_default model x n d w r t).
    Proof.
      intros Htext Hslot.
      pose read := (λ (_ : Id) xs,
        match xs with [y;k] => get model Attribute y k | _ => impossible_effect end).
      have Hid y k v q u : read x [y;k] v q u <-> get model Attribute y k v q u by done.
      rewrite -(AttrService.triple model (λ _, x) bad read Hid x n d w r t Hslot).
      split; intros (reply & mid & Hrun & Hfinish); exists reply,mid; split; try done.
      - exact (proj2 (Getattr.text_lookup _ _ _ _ _ Hevidence w x n key Htext reply mid) Hrun).
      - exact (proj1 (Getattr.text_lookup _ _ _ _ _ Hevidence w x n key Htext reply mid) Hrun).
    Qed.

    Theorem same_call f xs w r t :
      dispatch f xs w r t <-> call_object api f xs w r t.
    Proof.
      destruct xs as [|x [|n [|d [|y rest]]]]; try done.
      - exact (Getattr.same_call _ _ _ _ _ f [x;n] w r t Hevidence).
      - cbn [dispatch]. destruct (candidate f [x;n] w) as [[a b]|] eqn:Hcand; last done.
        apply Getattr.hit in Hcand as ([=] & Hf & key & Htext).
        subst a b. rewrite (Getattr.identified _ _ _ _ _ Hevidence w f Hf).
        destruct (direct_lookup model Attribute w x) as [probe|] eqn:Hroute.
        + by apply (direct _ _ _ _ probe).
        + rewrite /route Hroute. exact (slot _ _ _ _ _ _ _ Htext Hroute).
    Qed.

    (* A successful prefix supplies the default. Specialize only in
       those successor worlds. A prefix failure is outside the filter
       even when its exception would qualify as missing. *)
    Lemma after_success (source prefix : effect W Id Id) f x n w r t :
      (∀ q u, source w q u <-> prefix w q u) ->
      (∀ d u, prefix w (Returned d) u ->
        known u f = true ∧ is_Some (payload strings u n)) ->
      (chain source (λ d, call_object api f [x;n;d]) w r t <->
       chain prefix (route x n) w r t).
    Proof.
      intros Hentry Hnext.
      have Houter d u : prefix w (Returned d) u ->
          (call_object api f [x;n;d] u r t <-> route x n d u r t).
      { intros H. destruct (Hnext d u H) as [Hf Hn].
        rewrite -(same_call _ _ _ _ _). by rewrite -(triple_hit f x n d u Hf Hn). }
      split; intros ([d|e] & mid & Hrun & Hfinish).
      - apply Hentry in Hrun. exists (Returned d),mid. split; first done.
        by apply (Houter d mid Hrun).
      - exists (Raised e),mid. by rewrite -Hentry.
      - exists (Returned d),mid. rewrite Hentry. split; first done.
        by apply (Houter d mid Hrun).
      - exists (Raised e),mid. by rewrite Hentry.
    Qed.

    (* A caller that already uses the two-argument shortcut can opt
       into this extension. The same agreement transports typing,
       execution and adequacy via CallAgreement. *)
    Corollary same_pair_guard f xs w r t :
      dispatch f xs w r t <->
      call_object (Getattr.specialize strings known api) f xs w r t.
    Proof.
      rewrite same_call. symmetry. exact (Getattr.same_call _ _ _ _ _ f xs w r t Hevidence).
    Qed.
  End Dispatch.
End OptionalAttr.
