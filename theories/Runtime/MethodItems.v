From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Indexed Methods MethodArithmetic MethodIteration MethodChange.

Definition setitem_name : list Z := [95;95;115;101;116;105;116;101;109;95;95]%Z.
Definition delitem_name : list Z := [95;95;100;101;108;105;116;101;109;95;95]%Z.

Record item_methods (W Id E : Type) := ItemMethods {
  absent_item_method : list Z -> Id -> W -> E -> W -> Prop;
  box_subscript : Z -> effect W Id E;
  release_subscript : Id -> option E -> W -> W -> Prop
}.
Arguments absent_item_method {W Id E} _.
Arguments box_subscript {W Id E} _.
Arguments release_subscript {W Id E} _.

Section Items.
  Context `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : item_methods W Id E.
  Local Notation drop := (release_subscript protocol).
  Local Notation box := (box_subscript protocol).

  Definition item_method key :=
    invoke_or methods key (λ x, reject (absent_item_method protocol key x)).

  Definition mapping_fetch x key := item_method getitem_name x [key].
  Definition mapping_change :=
    change_call (item_method setitem_name) (item_method delitem_name).

  (* Assignment and deletion accept any successful Python result,
     including NotImplemented. Only its release can have more effects. *)
  Definition discard_item := discard_result drop.
  Definition mapping_update :=
    change_status (item_method setitem_name) (item_method delitem_name) drop.

  Definition boxed_call {X : Type} (action : X -> Id -> effect W Id E) x index :=
    chain (box index) (λ key, cleanup drop key (action x key)).

  Definition sequence_fetch := boxed_call mapping_fetch.
  Definition sequence_update value x index :=
    chain (boxed_call (mapping_change value) x index) discard_item.

  Lemma mapping_updated value x key w after :
    mapping_update value x key w (Returned tt) after <->
    exists result mid, mapping_change value x key w (Returned result) mid /\
      drop result None mid after.
  Proof. apply change_succeeded. Qed.

  Lemma mapping_failed value x key w e after :
    mapping_update value x key w (Raised e) after <->
    mapping_change value x key w (Raised e) after.
  Proof. apply change_failed. Qed.

  (* Even if the returned object aliases the boxed key, its own
     reference survives until the second release. *)
  Lemma sequence_updated value x index w after :
    sequence_update value x index w (Returned tt) after <->
    exists key first result second third,
      box index w (Returned key) first /\
      mapping_change value x key first (Returned result) second /\
      drop key None second third /\ drop result None third after.
  Proof.
    rewrite /sequence_update chain_returned. split.
    - intros (v & third & Hcall & _ & Hresult).
      apply chain_returned in Hcall as (key & first & Hbox & second & Hstep & Hkey).
      by exists key, first, v, second, third.
    - intros (key & first & v & second & third & Hbox & Hstep & Hkey & Hresult).
      exists v, third. split; last done. apply chain_returned. exists key, first.
      split; first done. by exists second.
  Qed.

  Lemma sequence_failed value x index w e after :
    sequence_update value x index w (Raised e) after <->
    box index w (Raised e) after \/ exists key first second,
      box index w (Returned key) first /\
      mapping_change value x key first (Raised e) second /\ drop key (Some e) second after.
  Proof.
    rewrite /sequence_update chain_raised /boxed_call chain_raised. split.
    - intros [[Hraw|Hraw]|(v & mid & _ & Heq & _)]; [by left| |discriminate].
      destruct Hraw as (key & first & Hbox & second & Hstep & Hdrop). right. by exists key, first, second.
    - intros [Hraw|(key & first & second & Hbox & Hstep & Hdrop)]; first by left; left.
      left. right. exists key, first. split; first done. by exists second.
  Qed.

  Context {m : Z}.
  Variable base : sequence_model W Id E m.
  Variable use_method : sequence_action -> W -> Id -> bool.

  (* Slot availability is tested before negative-index adjustment.
     Slot invocation sees the world left by that adjustment. *)
  Definition method_sequence : sequence_model W Id E m := {|
    seq_length := seq_length base;
    has_seq_length := has_seq_length base;
    has_action := has_action base;
    missing_action := missing_action base;
    read_item := λ x i w, if use_method Fetch w x
      then sequence_fetch x i w else read_item base x i w;
    write_item := λ value x i w,
      if use_method (match value with Some _ => Assign | None => Delete end) w x
      then sequence_update value x i w else write_item base value x i w
  |}.
End Items.
