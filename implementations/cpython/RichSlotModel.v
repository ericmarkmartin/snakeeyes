From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Exception Objects Calls Methods MethodProbe
  MethodComparison.
From SnakeEyes.CPython Require Import Probe TypeChecks RichModel.

Section Model.
  Context {W S E : Type} `{Countable Id}.
  Variable methods : method_model W Id S E.
  Variable protocol : comparison_protocol W Id E.
  Local Notation model := (method_comparisons methods protocol).
  Local Notation declined := (declined_object protocol).

  Definition rs_ready y (_ : Id) target :=
    cleanup (drop_target methods) target (invoke_target methods [y] target).

  (* Only lookup failures are cleared. A method-body exception returns
     through the slot with the exception still pending. *)
  Definition rs_missing (_ : Id) err : effect W Id E :=
    λ w out after, out = Returned declined ∧ clear_effect (clear_lookup_error protocol) err w after.

  Definition rs_action op x y :=
    probe_method methods (comparison_name op) (rs_ready y) rs_missing x.

  Lemma rs_inspect_decline :
    inspect_result protocol declined = consume_decline protocol.
  Proof. by rewrite /inspect_result bool_decide_true. Qed.

  Lemma rs_slot_attempt op x y w out after :
    has_comparison protocol w x = true ->
    chain (rs_action op x y) (inspect_result protocol) w out after ->
    method_attempt methods protocol op x y w out after.
  Proof.
    intros Hpresent (raw & mid & Hslot & Hreply).
    rewrite /method_attempt /lookup_comparison Hpresent.
    rewrite /rs_action /probe_method in Hslot.
    destruct (find_special (method_attrs methods) (comparison_name op) w x) as [d|].
    - destruct Hslot as (prepared & first & Hprepare & Hrun).
      exists prepared, first. split; first done. destruct prepared as [target|e].
      + by exists raw, mid.
      + destruct Hrun as [-> Hclear]. exists mid. split; first done.
        by rewrite rs_inspect_decline in Hreply.
    - destruct Hslot as [-> ->]. by rewrite rs_inspect_decline in Hreply.
  Qed.

  Variable class : W -> Id -> loc.
  Variable subclass : W -> loc -> loc -> bool.
  Variable installed : W -> loc -> bool.
  Variable slot : addr.

  Definition rs_slots : rich_slots W Id E := {|
    rd_class := class;
    rd_subclass := subclass;
    rd_table := λ w t, if installed w t then Some slot else None;
    rd_invoke := λ _, rs_action;
    rd_discard := release_comparison protocol
  |}.

  Lemma rs_consumption z :
    rd_consume model rs_slots z = inspect_result protocol z.
  Proof.
    rewrite /rd_consume /inspect_result.
    cbn [identical not_implemented method_comparisons].
    case_bool_decide; first by subst z. done.
  Qed.

  Definition rs_matches :=
    (forall w x, installed w (class w x) = has_comparison protocol w x) ∧
    (forall w x y, right_priority methods protocol w x y =
      (negb (same_type (class w x) (class w y)) && subclass w (class w y) (class w x) &&
        has_comparison protocol w y)).

  Lemma rs_agreement : rs_matches -> rich_agreement model rs_slots.
  Proof.
    intros [Hinstalled Hpriority]. constructor.
    - intros w x y. rewrite /rd_priority /rd_lookup.
      cbn [rd_table rd_class rd_subclass rs_slots prefer_reverse method_comparisons].
      rewrite Hpriority Hinstalled. by destruct (has_comparison protocol w y).
    - intros op x y w out after. rewrite /rd_attempt /rd_lookup.
      cbn [rd_table rd_class rs_slots try_compare method_comparisons].
      rewrite Hinstalled. destruct (has_comparison protocol w x) eqn:Hslot.
      + intros (raw & mid & Hcall & Hreply). apply rs_slot_attempt; first done.
        exists raw, mid. split; first done. destruct raw; first by rewrite rs_consumption in Hreply.
        done.
      + by rewrite /method_attempt /lookup_comparison Hslot.
  Qed.
End Model.
