From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Truth
  Indexed SequenceStorage GraphTuple GraphCollection GraphCollectionAPI GraphIndex
  GraphSlot GraphSigned GraphSize.
Local Open Scope Z_scope.

(* Truth gives priority to mp_length over sq_length. Each length
   route delegates to that protocol alone in the current world. *)
Inductive source := Immediate (b : bool) | Predicate | Via (protocol : length_protocol).

Section Dispatch.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable m : Z.
  Local Notation state := (queue_state Id).
  Local Notation count := (length_value m).
  Variable sq : sequence_model state Id Id m.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state count Id.
  Variable singleton : Id -> option bool.
  Variable has_bool : state -> Id -> bool.
  Variable invoke_bool : Id -> effect state bool Id.
  Local Notation sequence := (GraphSize.sequence cfg m sq).
  Local Notation mapping := (GraphSize.mapping cfg has_mapping).
  Local Notation size := (GraphSize.size cfg m sq has_mapping mapping_count).
  Implicit Types (w after : state) (x : Id) (k : array_kind)
    (h : sequence_header Id) (xs : list Id) (b : bool) (protocol : length_protocol).

  (* Exact arrays have the built-in count slots and no nb_bool.
     For all remaining identities the supplied singleton classifier
     accounts for True, False and None before any slot lookup. *)
  Definition boolean w x :=
    match family cfg w x with
    | Some _ => None
    | None =>
        match singleton x with
        | Some b => Some (Immediate b)
        | None => if has_bool w x then Some Predicate else None
        end
    end.

  Definition length_route w x :=
    match mapping w x with
    | Some _ => Some (Via MappingSize)
    | None => match sequence w x with Some _ => Some (Via SequenceSize) | None => None end
    end.

  Definition slots w x := (boolean w x,length_route w x).
  Definition choice w x := select_truth (slots w x).

  Definition predicate tag x : effect state bool Id :=
    match tag with
    | Immediate b => succeed b
    | Predicate => invoke_bool x
    | Via _ => λ _ _ _, False
    end.

  Definition measure tag x : effect state count Id :=
    match tag with
    | Via protocol => size protocol x
    | _ => λ _ _ _, False
    end.

  Definition truth := truth_call slots predicate measure.

  Lemma chooses_bool tag w x :
    choice w x = BoolSlot tag <->
    family cfg w x = None /\
      ((exists b, singleton x = Some b /\ tag = Immediate b) \/
       (singleton x = None /\ has_bool w x = true /\ tag = Predicate)).
  Proof.
    clear mapping_count invoke_bool.
    rewrite /choice /slots /select_truth /boolean.
    destruct (family cfg w x), (singleton x), (has_bool w x), (length_route w x);
      naive_solver.
  Qed.

  Lemma chooses_length tag w x :
    choice w x = LengthSlot tag <->
    boolean w x = None /\
      ((is_Some (mapping w x) /\ tag = Via MappingSize) \/
       (mapping w x = None /\ is_Some (sequence w x) /\ tag = Via SequenceSize)).
  Proof.
    clear mapping_count invoke_bool.
    rewrite /choice /slots /select_truth /length_route /is_Some.
    destruct (boolean w x), (mapping w x), (sequence w x); naive_solver.
  Qed.

  Lemma chooses_default w x :
    choice w x = DefaultTrue <->
      boolean w x = None /\ mapping w x = None /\ sequence w x = None.
  Proof.
    clear mapping_count invoke_bool.
    rewrite /choice /slots /select_truth /length_route.
    by destruct (boolean w x), (mapping w x), (sequence w x); naive_solver.
  Qed.

  Lemma by_boolean tag w x out after :
    choice w x = BoolSlot tag ->
    truth x w out after <-> predicate tag x w out after.
  Proof.
    intros Hroute. unfold choice in Hroute. split.
    - intros Hstep. destruct Hstep; congruence.
    - intros Hstep. by eapply TruthBool.
  Qed.

  Lemma by_count protocol w x n after :
    choice w x = LengthSlot (Via protocol) ->
    effect_at (size protocol x) w n after ->
    effect_at (truth x) w (length_truth n) after.
  Proof.
    intros Hroute Hlen out last. unfold choice in Hroute. split.
    - intros Hstep. destruct Hstep as [|s r final Hs Hi|]; try congruence.
      have Heq : s = Via protocol by congruence. subst s.
      destruct (proj1 (Hlen _ _) Hi) as [-> ->]. done.
    - intros [-> ->]. eapply TruthLength; first exact Hroute. by apply Hlen.
  Qed.

  Lemma immediate w x b :
    family cfg w x = None -> singleton x = Some b ->
    effect_at (truth x) w (Returned b) w.
  Proof.
    intros Hkind Hsingleton.
    have Hroute : choice w x = BoolSlot (Immediate b).
    { apply chooses_bool. split; first done. left. by exists b. }
    intros out last. exact (by_boolean _ _ _ _ _ Hroute).
  Qed.

  Lemma predicate_at w x out after :
    family cfg w x = None -> singleton x = None -> has_bool w x = true ->
    effect_at (invoke_bool x) w out after -> effect_at (truth x) w out after.
  Proof.
    intros Hkind Hsingleton Henabled Htest r last.
    have Hroute : choice w x = BoolSlot Predicate by apply chooses_bool; auto.
    rewrite (by_boolean _ _ _ _ _ Hroute). apply Htest.
  Qed.

  Lemma default_at w x :
    boolean w x = None -> mapping w x = None -> sequence w x = None ->
    effect_at (truth x) w (Returned true) w.
  Proof.
    intros Hb Hm Hs out after.
    have Hroute : choice w x = DefaultTrue by apply chooses_default.
    split.
    - exact (truth_default_result _ _ _ _ _ _ _ Hroute).
    - intros [-> ->]. by apply TruthDefault.
  Qed.

  Lemma builtin w x k h xs :
    view cfg w x = Some (k,h,xs) ->
    effect_at (truth x) w (length_truth (measured cfg m xs)) w.
  Proof.
    intros Hview. have Hkind := proj1 (observed cfg w x k h xs Hview).
    apply (by_count MappingSize).
    - apply chooses_length. rewrite /boolean /GraphSize.mapping Hkind.
      split; first done. left. split; last done. by eexists.
    - exact (GraphSize.builtin cfg m sq has_mapping mapping_count MappingSize w x k h xs Hview).
  Qed.

  Lemma stored w x k h xs :
    view cfg w x = Some (k,h,xs) -> Z.of_nat (length xs) <= m ->
    effect_at (truth x) w (Returned (negb (Nat.eqb (length xs) 0))) w.
  Proof.
    intros Hview Hfit.
    have Hstep := builtin w x k h xs Hview.
    destruct (count_fits cfg m xs Hfit) as (n & Hn & Hlength).
    rewrite Hn /length_truth Hlength in Hstep. by destruct (length xs).
  Qed.
End Dispatch.
