From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import countable.
From SnakeEyes.Runtime Require Import Result Effects Length Truth Methods MethodTruth.

(* A profile with two fixed singleton objects and a reserved type
   error. Releasing the result and the saved method has no visible
   effect in this profile. The invocation itself remains arbitrary. *)
Section Check.
  Context {Id : Type}.
  Variable classify : Id -> option bool.
  Variable bad : Id.

  Definition decode_verdict (raw : api_result Id Id) : api_result bool Id :=
    match raw with
    | Returned x => match classify x with Some b => Returned b | None => Raised bad end
    | Raised e => Raised e
    end.

  Context {W : Type}.
  Definition verdict_protocol : boolean_protocol W Id Id := {|
    exact_boolean := λ _ x,classify x;
    wrong_boolean := λ _ w e u,e = bad ∧ u = w;
    drop_boolean_result := λ _ _ w u,u = w
  |}.

  Definition checked_verdict (invoke : effect W Id Id) :=
    chain invoke (consume_boolean verdict_protocol).

  Lemma decode_result x w answer u :
    consume_boolean verdict_protocol x w answer u <->
    answer = decode_verdict (Returned x) ∧ u = w.
  Proof.
    destruct answer as [b|e].
    - rewrite boolean_returned. cbn [verdict_protocol exact_boolean drop_boolean_result decode_verdict].
      destruct (classify x); naive_solver.
    - rewrite boolean_raised.
      cbn [verdict_protocol exact_boolean wrong_boolean drop_boolean_result decode_verdict].
      destruct (classify x); naive_solver.
  Qed.

  Lemma checked_result invoke w answer u :
    checked_verdict invoke w answer u <->
    ∃ r, invoke w r u ∧ answer = decode_verdict r.
  Proof.
    split.
    - intros ([x|e] & mid & Hraw & Hcheck).
      + apply decode_result in Hcheck as [-> ->]. by exists (Returned x).
      + destruct Hcheck as [-> ->]. by exists (Raised e).
    - intros ([x|e] & Hraw & ->).
      + exists (Returned x),u. split; first done. by apply decode_result.
      + by exists (Raised e),u.
  Qed.

  (* The lookup and the binding plan are separate evidence. A class
     entry selected by name need not be a Python function descriptor. *)
  Context `{Countable Id} {Slot : Type}.
  Variable model : method_model W Id Slot Id.
  Variable len_key : list Z.
  Variable maximum : Z.
  Variable convert : Id -> effect W (length_value maximum) Id.

  Theorem verdict_slot d x w answer u :
    find_special (method_attrs model) bool_name w x = Some d ->
    direct_target model d x w = Some (Target d (Some x)) ->
    (∀ err before after, drop_target model (Target d (Some x)) err before after <-> after = before) ->
    method_truth model verdict_protocol len_key maximum convert x w answer u <->
      checked_verdict (call_function model d [x]) w answer u.
  Proof.
    intros Hfield Hdirect Hdrop.
    rewrite (bool_selected _ _ _ _ _ _ _ _ _ _ Hfield).
    unfold method_bool, chain, prepare_target. rewrite Hdirect. split.
    - intros ([target|e] & first & [Heq ->] & Hcall); last discriminate.
      injection Heq as ->. destruct Hcall as (last & Hrun & Hrelease).
      apply Hdrop in Hrelease. by subst u.
    - intros Hcall. exists (Returned (Target d (Some x))), w. split; first done.
      exists u. split; first done. by apply Hdrop.
  Qed.
End Check.
