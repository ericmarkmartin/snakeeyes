From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Indexed Collections
  IteratorAcquisition ListConversion.

(* A method on a non-exact dictionary or another mapping can supply any
   iterable, including an exact list of objects of its own choosing.
   There is no item-pair validation on the override of items(). *)
Record mapping_methods (W O E : Type) := MappingMethods {
  call_method : projection -> O -> effect W O E;
  explain_method : projection -> O -> O -> E -> W -> E -> W -> Prop
}.
Arguments MappingMethods {W O E} _ _.
Arguments call_method {W O E} _.
Arguments explain_method {W O E} _.

Section Method.
  Context {W O E : Type}.
  Variable p : list_conversion W O E.
  Variable methods : mapping_methods W O E.
  Variable plain_list : W -> O -> bool.
  Implicit Types (what : projection) (x raw : O).
  Local Notation call := (call_method methods).
  Local Notation slow what x := (convert p (explain_method methods what x) ConsumeInput).

  Definition output_as_list what x raw : effect W O E :=
    λ w, if plain_list w raw then succeed raw w else slow what x raw w.
  Definition invoke what x := chain (call what x) (output_as_list what x).

  Lemma method_failure what x w e after :
    effect_at (call what x) w (Raised e) after ->
    effect_at (invoke what x) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma method_list what x w raw mid :
    effect_at (call what x) w (Returned raw) mid -> plain_list mid raw = true ->
    effect_at (invoke what x) w (Returned raw) mid.
  Proof.
    intros Hcall Hlist. apply (chain_success_at _ _ raw w mid); first done.
    by rewrite /effect_at /output_as_list Hlist.
  Qed.

  Lemma method_other what x w raw mid out after :
    effect_at (call what x) w (Returned raw) mid -> plain_list mid raw = false ->
    effect_at (slow what x raw) mid out after ->
    effect_at (invoke what x) w out after.
  Proof.
    intros Hcall Hother Hslow. apply (chain_success_at _ _ raw w mid); first done.
    by rewrite /effect_at /output_as_list Hother.
  Qed.

  (* The exact-list test is made in the world left by the method.
     For a converted result the caller needs exactness in the later
     world left by dropping the temporary iterator. *)
  Lemma output_exact what x w y after :
    (forall raw mid, call what x w (Returned raw) mid -> plain_list mid raw = false ->
      slow what x raw mid (Returned y) after -> plain_list after y = true) ->
    invoke what x w (Returned y) after -> plain_list after y = true.
  Proof.
    intros Hshape H. apply chain_returned in H as (raw & mid & Hcall & Hout).
    rewrite /output_as_list in Hout. destruct (plain_list mid raw) eqn:Hexact.
    - destruct Hout as [He ->]. by injection He as ->.
    - exact (Hshape _ _ Hcall Hexact Hout).
  Qed.
End Method.

Section Projection.
  Context {W O E : Type}.
  Variable p : list_conversion W O E.
  Variable methods : mapping_methods W O E.
  Variable base : collection_model W O E.
  Local Notation run := (invoke p methods (exact_array base ListPayload)).
  Local Notation project what := (Project Mapping what).

  Definition model : collection_model W O E := {|
    arrays := arrays base;
    entries := entries base;
    exact_dict := exact_dict base;
    exact_array := exact_array base;
    materialize path x w seen r next :=
      match path with
      | Method what => seen = w /\ run what x w r next
      | _ => materialize base path x w seen r next
      end;
    new_dict := new_dict base;
    detach := detach base;
    drop_entries := drop_entries base;
    build_set := build_set base;
    set_elements := set_elements base
  |}.

  Lemma builtin what x w r after :
    exact_dict base w x = true ->
    collect_call model (project what) x w r after <->
    collect_call base (project what) x w r after.
  Proof. intros H. by rewrite /collect_call /select_route /= H. Qed.

  Lemma overridden what x w r after :
    exact_dict base w x = false ->
    collect_call model (project what) x w r after <->
    run what x w r after /\
      match r with Returned y => exact_array base ListPayload after y = true | Raised _ => True end.
  Proof.
    intros H. rewrite /collect_call /select_route /= H. split.
    - by intros (seen & [_ Hstep] & Hshape).
    - intros [Hstep Hshape]. by exists w.
  Qed.

  Lemma override_at what x w r after :
    exact_dict base w x = false -> effect_at (run what x) w r after ->
    (forall y, r = Returned y -> exact_array base ListPayload after y = true) ->
    effect_at (collect_call model (project what) x) w r after.
  Proof.
    intros Hother Hrun Hshape out done. rewrite (overridden _ _ _ _ _ Hother) Hrun.
    split; first by intros [H _]. intros [-> ->]. split; first done.
    destruct r; [by apply Hshape|done].
  Qed.
End Projection.
