From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Dictionary Names.
From SnakeEyes.Iris Require Import Contract Effects Keyed.

Section Names.
  Context {W O E : Type}.
  Variable model : name_model W O E.

  Definition valid target w x (_ : list Z) := valid_target model target w x.
  Definition any (_ : W) (_ : O) (_ : list Z) := True.

  Definition borrow_action x bytes w (out : api_result (option O) E) after :=
    match out with
    | Returned item => dict_borrow model x bytes w item after
    | Raised _ => False
    end.

  (* Decoding can run an error handler. The storage equation is needed
     when the decoded key is used, including after such a callback. *)
  Definition routes_to_dict x bytes w :=
    ∀ name mid, decode_name model Decode bytes w (Returned name) mid ->
      dictionary_route (lookups model) (dictionaries model) mid x.

  Lemma item_as_dict x bytes w out after :
    routes_to_dict x bytes w ->
    name_lookup model ItemName x bytes w out after ↔ name_lookup model DictName x bytes w out after.
  Proof.
    intros Hroute. simpl. split; intros H; destruct H as [e last Hbad|k mid res done last Hkey Hget Hdrop].
    - by apply DecodeError.
    - eapply Decoded; [exact Hkey| |exact Hdrop].
      by rewrite -(exact_item _ _ _ _ k (Hroute k mid Hkey)).
    - by apply DecodeError.
    - eapply Decoded; [exact Hkey| |exact Hdrop].
      by rewrite (exact_item _ _ _ _ k (Hroute k mid Hkey)).
  Qed.

  Context {Σ : gFunctors} {H P V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable name : P -> list Z -> iProp Σ.

  Definition decode_spec how := unary_spec runtime name (decode_name model how).
  Definition read_spec kind := keyed_spec runtime receiver name any (read_name model kind).
  Definition has_spec kind policy :=
    keyed_spec runtime receiver name any (named_presence model kind policy).
  Definition delete_spec target :=
    keyed_spec runtime receiver name (valid target) (λ x k, name_write model target x k None).
  Definition set_spec target :=
    assign_spec runtime receiver name (valid target) (λ x k y, name_write model target x k (Some y)).
  Definition lookup_spec target :=
    keyed_spec runtime receiver name (valid target) (name_lookup model target).
  Definition get_spec (denotes : V -> option H -> Prop) live address :=
    borrow_spec runtime receiver name (valid DictName) denotes live address borrow_action.

  Lemma run_reporting kind entry p q x bytes w :
    has_spec kind ReportUnraisable entry -∗ receiver p x -∗ name q bytes -∗ runtime w None -∗
    run entry (p,q) (λ out, receiver p x ∗ name q bytes ∗
      ∃ b after, ⌜out = Returned b ∧ named_presence model kind ReportUnraisable x bytes w out after⌝ ∗
        runtime after None)%I.
  Proof.
    apply (run_keyed_success runtime receiver name any
      (named_presence model kind ReportUnraisable) entry p q x bytes w I).
    intros out after Hout. destruct Hout; eauto; discriminate.
  Qed.

  Lemma run_item_as_dict entry p q x bytes w :
    routes_to_dict x bytes w ->
    lookup_spec ItemName entry -∗ receiver p x -∗ name q bytes -∗ runtime w None -∗
    run_effect runtime entry (p,q) (name_lookup model DictName x bytes) w
      (λ _ _, receiver p x ∗ name q bytes)%I.
  Proof.
    iIntros (Hroute) "Hapi Hp Hq Hw".
    iApply (run_keyed runtime receiver name (valid ItemName) (name_lookup model ItemName)
      entry p q x bytes w _ I with "Hapi Hp Hq Hw").
    iIntros (out after Hstep) "Hp Hq Hw". iExists after. iFrame.
    iPureIntro. by apply (item_as_dict _ _ _ _ _ Hroute).
  Qed.
End Names.
