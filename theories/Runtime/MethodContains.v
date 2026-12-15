From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Search IterSearch Methods MethodProbe.
Require SnakeEyes.Runtime.Metadata.
Local Open Scope Z_scope.

Definition contains_name := Metadata.ascii "__contains__"%string.
Inductive membership_handler (S : Type) :=
| PythonContains
| NativeContains (slot : S).
Arguments PythonContains {S}.
Arguments NativeContains {S} _.

Record membership_protocol (W O C S E : Type) := {
  fallback_search : search_model W O C E;
  membership_slot : W -> O -> option (membership_handler S);
  native_contains : S -> O -> O -> effect W bool E;
  none_singleton : O;
  disabled_container : O -> W -> E -> W -> Prop;
  membership_truth : O -> effect W bool E;
  release_answer : O -> option E -> W -> W -> Prop
}.
Arguments fallback_search {W O C S E} _.
Arguments membership_slot {W O C S E} _.
Arguments native_contains {W O C S E} _.
Arguments none_singleton {W O C S E} _.
Arguments disabled_container {W O C S E} _.
Arguments membership_truth {W O C S E} _.
Arguments release_answer {W O C S E} _.

Section Contains.
  Context {W Slot C S E : Type} `{Countable Id}.
  Variable limit : Z.
  Variable methods : method_model W Id Slot E.
  Variable p : membership_protocol W Id C S E.
  Local Notation lookup := (find_special (method_attrs methods) contains_name).
  Local Notation slot := (membership_slot p).
  Local Notation base := (fallback_search p).
  Local Notation invoke := (invoke_target methods).
  Local Notation drop := (drop_target methods).
  Local Notation release := (release_answer p).
  Local Notation iter := (iter_contains limit base).

  Definition interpret_answer v := cleanup release v (membership_truth p v).

  (* __contains__ may return an arbitrary object. Release the captured
     target before the truth test and release its answer afterwards.
     A target of None disables membership even for an iterable. *)
  Definition contains_ready key x t : effect W bool E :=
    if bool_decide (method_function t = none_singleton p)
    then λ w out after, exists mid, drop t None w mid /\
        reject (disabled_container p x) mid out after
    else chain (cleanup drop t (invoke [key] t)) interpret_answer.

  Definition contains_missing key x (err : option E) : effect W bool E :=
    match err with
    | None => iter x key
    | Some e => λ w out after, out = Raised e /\ after = w
    end.

  Definition python_contains x key :=
    probe_method methods contains_name (contains_ready key) (contains_missing key) x.

  Definition contains_handler choice := match choice with
    | Some PythonContains => python_contains
    | Some (NativeContains s) => native_contains p s
    | None => iter
    end.

  Definition has_contains w x := match slot w x with Some _ => true | None => false end.
  Definition invoke_membership x key : effect W bool E := λ w, contains_handler (slot w x) x key w.

  Definition membership_search := with_membership base has_contains invoke_membership.

  Lemma iteration_only op x key w out after :
    (op ≠ Contains \/ slot w x = None) ->
    search_call limit membership_search op x key w out after <->
      iter_search limit base op x key w out after.
  Proof.
    intros Hroute. rewrite dispatch_search.
    have Habsent : use_contains membership_search op w x = false.
    { destruct op; try done. destruct Hroute as [Hbad|Hslot]; first contradiction.
      unfold use_contains, membership_search, with_membership. simpl. by rewrite /has_contains Hslot. }
    rewrite Habsent. symmetry. exact (iter_with_membership limit base has_contains invoke_membership op x key w out after).
  Qed.

  Lemma member_selected x key w handler :
    slot w x = Some handler -> forall out after,
    search_call limit membership_search Contains x key w out after <->
      chain (contains_handler (Some handler) x key) (λ b, succeed (membership_result b)) w out after.
  Proof.
    intros Hslot out after. rewrite dispatch_search.
    have Hpresent : use_contains membership_search Contains w x = true.
    { change (has_contains w x = true). by rewrite /has_contains Hslot. }
    rewrite Hpresent /member_call /chain. simpl. by rewrite /invoke_membership Hslot.
  Qed.

  Lemma missing_member x key w :
    lookup w x = None -> python_contains x key w = iter x key w.
  Proof. intros Hlookup. by rewrite /python_contains (probe_missing _ _ _ _ _ _ Hlookup). Qed.

  Lemma failed_member_getter x key w d e first :
    lookup w x = Some d -> effect_at (prepare_target methods d x) w (Raised e) first ->
    effect_at (python_contains x key) w (Raised e) first.
  Proof.
    intros Hlookup Hprepare out after.
    by rewrite /python_contains (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare).
  Qed.

  Lemma disabled_member x key w d t first out after :
    lookup w x = Some d -> effect_at (prepare_target methods d x) w (Returned t) first ->
    method_function t = none_singleton p ->
    python_contains x key w out after <->
      exists mid, drop t None first mid /\ reject (disabled_container p x) mid out after.
  Proof.
    intros Hlookup Hprepare Hnone.
    rewrite /python_contains (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare).
    by rewrite /resume_probe /contains_ready bool_decide_true.
  Qed.

  Lemma member_answer x key w d t first value mid ready result final after :
    lookup w x = Some d -> effect_at (prepare_target methods d x) w (Returned t) first ->
    method_function t ≠ none_singleton p ->
    effect_at (invoke [key] t) first (Returned value) mid ->
    (forall next, drop t None mid next <-> next = ready) ->
    effect_at (membership_truth p value) ready result final ->
    (forall next, release value (pending result) final next <-> next = after) ->
    effect_at (python_contains x key) w result after.
  Proof.
    intros Hlookup Hprepare Hnone Hcall Hdrop Htruth Hrelease out last.
    rewrite /python_contains (probe_at _ _ _ _ _ _ _ _ _ Hlookup Hprepare).
    rewrite /resume_probe /contains_ready (bool_decide_false _ Hnone).
    apply (chain_success_at _ _ value first ready).
    - apply (cleanup_at _ _ _ _ _ mid); done.
    - apply (cleanup_at _ _ _ _ _ final); done.
  Qed.

  Lemma member_result x key w b mid :
    slot w x = Some PythonContains ->
    effect_at (python_contains x key) w (Returned b) mid ->
    effect_at (search_call limit membership_search Contains x key) w (Returned (membership_result b)) mid.
  Proof.
    intros Hslot Hcall out after. rewrite (member_selected _ _ _ _ Hslot).
    exact (chain_at _ (λ v, succeed (membership_result v)) b w mid Hcall out after).
  Qed.

  Lemma count_after_member x key w mid result after :
    slot w x = Some PythonContains ->
    effect_at (python_contains x key) w (Returned true) mid ->
    effect_at (iter_search limit base Count x key) mid result after ->
    effect_at (count_if_present limit membership_search x key) w result after.
  Proof.
    intros Hslot Hpresent Hcount. unfold count_if_present.
    eapply chain_success_at; first exact (member_result _ _ _ _ _ Hslot Hpresent).
    intros out final. change (search_call limit membership_search Count x key mid out final <-> out = result /\ final = after).
    rewrite iteration_only; [by left|by apply Hcount].
  Qed.

  Lemma count_after_error x key w e after :
    slot w x = Some PythonContains ->
    effect_at (python_contains x key) w (Raised e) after ->
    effect_at (count_if_present limit membership_search x key) w (Raised e) after.
  Proof.
    intros Hslot Herror. apply chain_error_at.
    intros out final. rewrite (member_selected _ _ _ _ Hslot).
    exact (chain_error_at _ (λ v, succeed (membership_result v)) e _ _ Herror out final).
  Qed.

  Lemma count_after_miss x key w after :
    slot w x = Some PythonContains ->
    effect_at (python_contains x key) w (Returned false) after ->
    effect_at (count_if_present limit membership_search x key) w (Returned 0) after.
  Proof.
    intros Hslot Hmiss. unfold count_if_present.
    eapply chain_success_at; first exact (member_result _ _ _ _ _ Hslot Hmiss).
    by intros.
  Qed.
End Contains.
