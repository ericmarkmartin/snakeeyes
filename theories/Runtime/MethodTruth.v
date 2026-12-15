From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Length Truth Methods.

Definition bool_name : list Z := [95; 95; 98; 111; 111; 108; 95; 95]%Z.

(* The exact Boolean test recognizes the two Boolean values. In
   particular a plain integer 0 or 1 is not accepted here. *)
Record boolean_protocol (W Id E : Type) := {
  exact_boolean : W -> Id -> option bool;
  wrong_boolean : Id -> W -> E -> W -> Prop;
  drop_boolean_result : Id -> option E -> W -> W -> Prop
}.
Arguments exact_boolean {W Id E} _.
Arguments wrong_boolean {W Id E} _.
Arguments drop_boolean_result {W Id E} _.

Section Conversion.
  Context {W Id E : Type}.
  Variable protocol : boolean_protocol W Id E.

  Definition check_boolean value : effect W bool E :=
    fun w => match exact_boolean protocol w value with
    | Some b => succeed b w
    | None => reject (wrong_boolean protocol value) w
    end.

  Definition consume_boolean value :=
    cleanup (drop_boolean_result protocol) value (check_boolean value).

  Lemma boolean_returned value w b after :
    consume_boolean value w (Returned b) after <->
    exact_boolean protocol w value = Some b /\
      drop_boolean_result protocol value None w after.
  Proof.
    rewrite /consume_boolean /cleanup /check_boolean.
    destruct (exact_boolean protocol w value) as [v|].
    - split.
      + intros (mid & [He ->] & Hdrop). injection He as ->. done.
      + intros [[= ->] Hdrop]. by exists w.
    - split; [intros (mid & (e & He & _) & _)|intros [He _]]; discriminate.
  Qed.

  Lemma boolean_raised value w e after :
    consume_boolean value w (Raised e) after <->
    exact_boolean protocol w value = None /\ exists mid,
      wrong_boolean protocol value w e mid /\
      drop_boolean_result protocol value (Some e) mid after.
  Proof.
    rewrite /consume_boolean /cleanup /check_boolean.
    destruct (exact_boolean protocol w value) as [v|].
    - split; [intros (mid & [He _] & _)|intros [He _]]; discriminate.
    - split.
      + intros (mid & (err & He & Herror) & Hdrop).
        injection He as ->. split; first done. by exists mid.
      + intros [_ (mid & Herror & Hdrop)]. exists mid. split; last done. by exists e.
  Qed.
End Conversion.

Section Call.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : method_model W Id Slot E.
  Variable protocol : boolean_protocol W Id E.

  (* Keep the target until the result has been checked and released.
     The same order applies if checking the result raises. Unlike the
     length protocol, the release can see the pending type error. *)
  Definition call_boolean t :=
    cleanup (drop_target model) t
      (chain (invoke_target model [] t) (consume_boolean protocol)).

  Definition method_bool d x :=
    chain (prepare_target model d x) call_boolean.

  Lemma method_bool_returned d x w b after :
    method_bool d x w (Returned b) after <->
    exists t first value mid last,
      prepare_target model d x w (Returned t) first /\
      invoke_target model [] t first (Returned value) mid /\
      exact_boolean protocol mid value = Some b /\
      drop_boolean_result protocol value None mid last /\
      drop_target model t None last after.
  Proof.
    rewrite /method_bool chain_returned /call_boolean /cleanup /=.
    split.
    - intros (t & first & Hprep & last & Hchain & Hdrop).
      apply chain_returned in Hchain as (value & mid & Hcall & Hcheck).
      apply boolean_returned in Hcheck as [Hbool Hvalue].
      by exists t, first, value, mid, last.
    - intros (t & first & value & mid & last & Hprep & Hcall & Hbool & Hvalue & Hdrop).
      exists t, first. split; first done. exists last. split; last done.
      apply chain_returned. exists value, mid. split; first done.
      by apply boolean_returned.
  Qed.

  Lemma method_bool_raised d x w e after :
    method_bool d x w (Raised e) after <->
      prepare_target model d x w (Raised e) after \/
      exists t first last, prepare_target model d x w (Returned t) first /\
        (invoke_target model [] t first (Raised e) last \/
         exists value mid error,
           invoke_target model [] t first (Returned value) mid /\
           exact_boolean protocol mid value = None /\
           wrong_boolean protocol value mid e error /\
           drop_boolean_result protocol value (Some e) error last) /\
        drop_target model t (Some e) last after.
  Proof.
    rewrite /method_bool chain_raised /call_boolean /cleanup /=.
    split.
    - intros [Hrun|Hrun]; first by left.
      destruct Hrun as (t & first & Hprep & last & Hcall & Hdrop).
      right. exists t, first, last. split; first done. split; last done.
      apply chain_raised in Hcall as [Hcall|Hcall]; first by left.
      destruct Hcall as (value & mid & Hcall & Hcheck).
      apply boolean_raised in Hcheck as [Hbool (error & Herror & Hvalue)].
      right. by exists value, mid, error.
    - intros [Hrun|Hrun]; first by left.
      destruct Hrun as (t & first & last & Hprep & Hcall & Hdrop).
      right. exists t, first. split; first done. exists last. split; last done.
      apply chain_raised. destruct Hcall as [Hcall|Hcall]; first by left.
      destruct Hcall as (value & mid & error & Hcall & Hbool & Herror & Hvalue).
      right. exists value, mid. split; first done. apply boolean_raised.
      split; first done. by exists error.
  Qed.

  Lemma direct_bool d x w t out after :
    direct_target model d x w = Some t ->
    method_bool d x w out after <-> call_boolean t w out after.
  Proof.
    intros Htarget. rewrite /method_bool /chain /prepare_target Htarget /succeed.
    split; [by intros (r & first & [-> ->] & Hrun)|intros Hrun; by exists (Returned t), w].
  Qed.

  (* The call can change the world, even deleting the selected class
     entry. Neither the target nor its leading argument is re-resolved. *)
  Lemma exact_method_bool d x w t value mid b last final :
    direct_target model d x w = Some t ->
    (forall out first, invoke_target model [] t w out first -> out = Returned value /\ first = mid) ->
    exact_boolean protocol mid value = Some b ->
    (forall next, drop_boolean_result protocol value None mid next -> next = last) ->
    (forall next, drop_target model t None last next -> next = final) ->
    forall out after, method_bool d x w out after -> out = Returned b /\ after = final.
  Proof.
    intros Htarget Hcall Hbool Hvalue Hdrop out after Hrun.
    apply (direct_bool _ _ _ _ _ _ Htarget) in Hrun as (ready & Hchain & Hrelease).
    destruct Hchain as (r & first & Hbody & Hconsume).
    destruct (Hcall _ _ Hbody) as [-> ->]. simpl in Hconsume.
    destruct out as [v|e].
    - apply boolean_returned in Hconsume as [Hcheck Hready].
      specialize (Hvalue _ Hready). subst ready. split; [congruence|by apply Hdrop].
    - apply boolean_raised in Hconsume as [Hcheck _]. congruence.
  Qed.

  Lemma invalid_method_bool d x w t value mid :
    direct_target model d x w = Some t ->
    (forall out first, invoke_target model [] t w out first -> out = Returned value /\ first = mid) ->
    exact_boolean protocol mid value = None ->
    forall out after, method_bool d x w out after ->
      exists e error last, out = Raised e /\
        wrong_boolean protocol value mid e error /\
        drop_boolean_result protocol value (Some e) error last /\
        drop_target model t (Some e) last after.
  Proof.
    intros Htarget Hcall Hbool out after Hrun.
    apply (direct_bool _ _ _ _ _ _ Htarget) in Hrun as (ready & Hchain & Hrelease).
    destruct Hchain as (r & first & Hbody & Hconsume).
    destruct (Hcall _ _ Hbody) as [-> ->]. simpl in Hconsume.
    destruct out as [v|e].
    - apply boolean_returned in Hconsume as [Hcheck _]. congruence.
    - apply boolean_raised in Hconsume as [_ (error & Herror & Hvalue)].
      by exists e, error, ready.
  Qed.
End Call.


Section Routing.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : method_model W Id Slot E.
  Variable protocol : boolean_protocol W Id E.
  Variable len_key : list Z.
  Variable maximum : Z.
  Variable convert_length : Id -> effect W (length_value maximum) E.
  Local Notation attrs := (method_attrs model).

  (* Class-based effective slots for Python-defined methods. Other
     bindings, including extension types with different sq_length and
     mp_length, may use the more general truth_call directly. *)
  Definition method_slots w x :=
    (find_special attrs bool_name w x, find_special attrs len_key w x).

  Definition method_truth :=
    truth_call method_slots (method_bool model protocol) (method_length model maximum convert_length).

  Lemma select_method_bool w x d :
    select_truth (method_slots w x) = BoolSlot d <-> find_special attrs bool_name w x = Some d.
  Proof.
    rewrite /method_slots /select_truth.
    destruct (find_special attrs bool_name w x), (find_special attrs len_key w x);
      split; congruence.
  Qed.

  Lemma select_method_length w x d :
    select_truth (method_slots w x) = LengthSlot d <->
    find_special attrs bool_name w x = None /\ find_special attrs len_key w x = Some d.
  Proof.
    rewrite /method_slots /select_truth.
    destruct (find_special attrs bool_name w x), (find_special attrs len_key w x);
      split; (intros He; split; congruence) || (intros [Ha Hb]; congruence).
  Qed.

  Lemma select_method_default w x :
    select_truth (method_slots w x) = DefaultTrue <->
    find_special attrs bool_name w x = None /\ find_special attrs len_key w x = None.
  Proof.
    rewrite /method_slots /select_truth.
    destruct (find_special attrs bool_name w x), (find_special attrs len_key w x);
      split; (intros He; split; congruence) || (intros [Ha Hb]; congruence).
  Qed.

  Lemma bool_selected w x d out after :
    find_special attrs bool_name w x = Some d ->
    method_truth x w out after <-> method_bool model protocol d x w out after.
  Proof.
    intros Hfound. apply (proj2 (select_method_bool _ _ _)) in Hfound.
    split; last by apply TruthBool.
    intros Hrun. destruct Hrun; congruence.
  Qed.

  Lemma length_selected w x d out after :
    find_special attrs bool_name w x = None -> find_special attrs len_key w x = Some d ->
    method_truth x w out after <->
      exists n, out = length_truth n /\ method_length model maximum convert_length d x w n after.
  Proof.
    intros Hbool Hlen.
    have Hchoice := proj2 (select_method_length _ _ _) (conj Hbool Hlen).
    split.
    - intros Hrun. destruct Hrun as [|s n after Hs Hcall|]; try congruence.
      assert (s = d) by congruence. subst s. by exists n.
    - intros (n & -> & Hcall). eapply TruthLength; eassumption.
  Qed.

  Lemma no_method_selected w x out after :
    find_special attrs bool_name w x = None -> find_special attrs len_key w x = None ->
    method_truth x w out after <-> out = Returned true /\ after = w.
  Proof.
    intros Hbool Hlen.
    have Hchoice := proj2 (select_method_default _ _) (conj Hbool Hlen).
    split; [by apply truth_default_result|intros [-> ->]; by apply TruthDefault].
  Qed.
End Routing.
