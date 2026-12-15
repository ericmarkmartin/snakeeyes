From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionFilter Protocol Iteration IteratorObjects.

Inductive iteration_fault (O : Type) :=
| MissingIterator (kind : iteration_kind) (obj : O)
| InvalidIterator (kind : iteration_kind) (obj : O).
Arguments MissingIterator {O} _ _.
Arguments InvalidIterator {O} _ _.

(* The effective slot, its implementation, the type-error path and
   release of invalid results are independently refinable. *)
Record iteration_protocol (W O S E : Type) := IterationProtocol {
  iterator_objects : iterator_model W O E;
  iteration_slot : iteration_kind -> W -> O -> option S;
  call_iterator : iteration_kind -> S -> O -> effect W O E;
  iteration_failure : iteration_fault O -> W -> E -> W -> Prop;
  release_iterator : O -> option E -> W -> W -> Prop
}.
Arguments iterator_objects {W O S E} _.
Arguments iteration_slot {W O S E} _.
Arguments call_iterator {W O S E} _.
Arguments iteration_failure {W O S E} _.
Arguments release_iterator {W O S E} _.

Section Get.
  Context {W O S E : Type}.
  Variable protocol : iteration_protocol W O S E.
  Local Notation objects := (iterator_objects protocol).
  Local Notation has := (features objects).
  Local Notation lookup := (iteration_slot protocol).
  Local Notation invoke := (call_iterator protocol).
  Local Notation fault why := (reject (iteration_failure protocol why)).
  Local Notation release := (release_iterator protocol).

  Definition iterator_valid kind w value := supports (iter_check kind) (has w value).

  (* Test the result after the slot returns. An invalid result is
     released with the validation error already pending. *)
  Definition validate_iterator kind value : effect W O E := λ w,
    if iterator_valid kind w value then succeed value w else
      cleanup release value (fault (InvalidIterator kind value)) w.

  Definition iterator_route kind (route : iter_route S) x : effect W O E :=
    match route with
    | IterMethod s => chain (invoke kind s x) (validate_iterator kind)
    | SequenceFallback => match kind with
      | Synchronous => create_iterator objects (ByIndex x)
      | Asynchronous => fault (MissingIterator kind x)
      end
    | NotIterable => fault (MissingIterator kind x)
    end.

  Definition iterator_choice kind x w := iter_dispatch kind (lookup kind w x) (has w x).
  Definition get_iterator := get_iter_call has lookup iterator_route.

  Lemma validation_pass kind value w out after :
    validate_iterator kind value w (Returned out) after <->
    iterator_valid kind w value = true /\ out = value /\ after = w.
  Proof.
    rewrite /validate_iterator. destruct (iterator_valid kind w value).
    - rewrite /succeed. split; [intros [He ->]; by injection He as ->|by intros [_ [-> ->]]].
    - split; [intros (mid & (e & He & _) & _)|intros [He _]]; discriminate.
  Qed.

  Lemma validation_error kind value w e after :
    validate_iterator kind value w (Raised e) after <->
    iterator_valid kind w value = false /\ exists mid,
      iteration_failure protocol (InvalidIterator kind value) w e mid /\
      release value (Some e) mid after.
  Proof.
    rewrite /validate_iterator. destruct (iterator_valid kind w value).
    - split; [intros [He _]|intros [He _]]; discriminate.
    - split.
      + intros (mid & (err & He & Hfail) & Hdrop). injection He as <-. by split; last exists mid.
      + intros [_ (mid & Hfail & Hdrop)]. exists mid. split; last done. by exists e.
  Qed.

  Lemma route_valid kind route x w it after :
    iterator_route kind route x w (Returned it) after ->
    route ≠ NotIterable /\ iterator_valid kind after it = true.
  Proof.
    destruct route as [s| |].
    - rewrite /iterator_route chain_returned.
      intros (v & mid & Hslot & Hvalid). apply validation_pass in Hvalid as [Hv [-> ->]]. done.
    - destruct kind.
      + intros Hcreate. split; first done. exact (proj2 (created_cursor _ _ _ _ _ Hcreate)).
      + intros (e & He & _). discriminate.
    - intros (e & He & _). discriminate.
  Qed.

  Lemma get_iterator_exact kind x w out after :
    get_iterator kind x w out after <-> iterator_route kind (iterator_choice kind x w) x w out after.
  Proof.
    split; first by intros [H _].
    intros Hroute. split; first done. destruct out; last done. exact (route_valid _ _ _ _ _ _ Hroute).
  Qed.

  Lemma selected_success kind x s w it after :
    lookup kind w x = Some s ->
    get_iterator kind x w (Returned it) after <->
      invoke kind s x w (Returned it) after /\ iterator_valid kind after it = true.
  Proof.
    intros Hslot. rewrite get_iterator_exact /iterator_choice Hslot /iter_dispatch
      /iterator_route chain_returned. split.
    - intros (v & mid & Hcall & Hvalid). apply validation_pass in Hvalid as [Hv [-> ->]]. done.
    - intros [Hcall Hv]. exists it, after. split; first done. by apply validation_pass.
  Qed.

  Lemma selected_error kind x s w e after :
    lookup kind w x = Some s ->
    get_iterator kind x w (Raised e) after <->
      invoke kind s x w (Raised e) after \/ exists value mid first,
        invoke kind s x w (Returned value) mid /\ iterator_valid kind mid value = false /\
        iteration_failure protocol (InvalidIterator kind value) mid e first /\
        release value (Some e) first after.
  Proof.
    intros Hslot. rewrite get_iterator_exact /iterator_choice Hslot /iter_dispatch
      /iterator_route chain_raised. split; intros [H|H]; first by left.
    - destruct H as (v & mid & Hcall & Hvalid).
      apply validation_error in Hvalid as [Hv (first & Hfail & Hdrop)].
      right. by exists v, mid, first.
    - by left.
    - destruct H as (v & mid & first & Hcall & Hv & Hfail & Hdrop).
      right. exists v, mid. split; first done. apply validation_error. by split; last exists first.
  Qed.

  Lemma fallback_sequence x w out after :
    lookup Synchronous w x = None -> supports CheckSequence (has w x) = true ->
    get_iterator Synchronous x w out after <-> create_iterator objects (ByIndex x) w out after.
  Proof.
    intros Hslot Hseq. by rewrite get_iterator_exact /iterator_choice Hslot /iter_dispatch Hseq.
  Qed.

  Lemma no_async_fallback x w out after :
    lookup Asynchronous w x = None ->
    get_iterator Asynchronous x w out after <->
      fault (MissingIterator Asynchronous x) w out after.
  Proof. intros Hslot. by rewrite get_iterator_exact /iterator_choice Hslot. Qed.
End Get.

Section Next.
  Context {W O E : Type}.
  Variable advance : O -> effect W (option O) E.
  Variable stop : E -> bool.
  Variable dismiss : E -> W -> W -> Prop.

  Definition normalize_next := @filter_result W O E stop dismiss.
  Definition iterator_next x := filter_exception stop dismiss (advance x).

  Lemma iterator_next_exact x w out after :
    iterator_next x w out after <->
      next_call advance stop dismiss x w
        (match out with Returned item => item | Raised _ => None end) (pending out) after.
  Proof.
    split.
    - intros ([item|e] & mid & Hcall & Hstep).
      + destruct Hstep as [-> ->]. by constructor.
      + rewrite /filter_result in Hstep. destruct (stop e) eqn:Hstop.
        * destruct Hstep as [-> Hd]. by eapply NextStop; eassumption.
        * destruct Hstep as [-> ->]. by apply NextError.
    - destruct out as [item|e]; simpl; intros Hnext; inversion Hnext; subst.
      + by exists (Returned item), after.
      + match goal with
        | H : advance _ _ (Raised ?err) ?mid |- _ =>
            exists (Raised err), mid; split; first done end.
        rewrite /filter_result. by match goal with H : stop _ = true |- _ => rewrite H end.
      + exists (Raised e), after. split; first done. rewrite /filter_result.
        by match goal with H : stop _ = false |- _ => rewrite H end.
  Qed.

  Lemma next_at x w raw mid out after :
    effect_at (advance x) w raw mid ->
    iterator_next x w out after <-> normalize_next raw mid out after.
  Proof. apply filter_at. Qed.
End Next.
