From Stdlib Require Import PeanoNat ssreflect.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects CodeNames.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower
  ExpressionOwnership ExpressionBoundary SortServices Block BlockTyping RootCoverage
  Normalize NormalizeState NormalizeOperands NormalizeLedger NormalizeServices.

Section Transfer.
  Context `{EqDecision Name} {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable policy : call_policy.
  Local Notation emit := (emit_expression (frame_layout table locals)).
  Local Notation plan_ok := (services_plan api table locals γ heap extra policy).
  Local Notation assigns := (services_assign api table locals γ heap extra policy).

  Definition preserves_services e :=
    ∀ code, emit e = Some code ->
    ∀ n before stack, embedded locals before ->
      plan_ok (normalize e) code (saved_one stack) n before stack.

  Lemma argument_services args :
    Forall preserves_services args ->
    ∀ code, emit_each emit args = Some code ->
    ∀ n before stack, embedded locals before ->
      plan_ok (schedule normalize args) code (saved_many (length args) stack) n before stack.
  Proof.
    induction 1 as [|x args Hx _ IH]; intros code Hcode n before stack He.
    - injection Hcode as <-. apply services_existing. exists []. repeat split. constructor.
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      cbn [schedule]. eapply services_splice; first exact (Hx a Ha _ _ _ He).
      intros mid current Hg (v & -> & Hv). rewrite -(app_nil_r b). eapply services_splice.
      + eapply (IH b Hb). by eapply grows_embedded.
      + intros after last Hmore (vs & Hlen & -> & Hvs). apply services_existing.
        exists (v::vs). cbn [length rev]. split; first by rewrite Hlen.
        rewrite -app_assoc. split; first done. constructor; last done. by eapply grows_stored.
  Qed.

  Lemma global_services i x n before stack :
    name_ids (name_literals table) !! i = Some x ->
    plan_ok (assign (Expr.Global i)) [LoadNameLiteral i; ResolveGlobal]
      (saved_one stack) n before stack.
  Proof.
    intros Hi rest w tail stmt Hcover [_ Hmore] Hk.
    refine (assigns _ ResolveGlobal [ObjectValue x] stack n before eq_refl
      (segment_global _ _ _ _ i x Hi) rest w tail stmt _ _ Hk).
    - by eapply tracks_name.
    - apply (Hmore (ObjectValue x) w).
      change (option_effect (E:=Id) (ObjectValue <$> name_ids (name_literals table) !! i)
        w (Returned (ObjectValue x)) w). by rewrite Hi.
  Qed.

  (* All continuation obligations are conditional on the actual
     preceding successful actions. No proof of a suffix is needed
     when a preceding action raises or a nested call diverges. *)
  Theorem expression_services e : preserves_services e.
  Proof.
    induction e as [name|i|i|i|x key IHx IHkey|f args IHf IHargs|z|x IH|s IH]
      using Expr.expression_induction; intros code Hcode n before stack He.
    - apply fmap_Some in Hcode as (i & Hi & ->).
      apply (assigns _ (ReadLocal i) [] stack _ _ eq_refl). by apply segment_local.
    - cbn [emit_expression frame_layout constant_count] in Hcode.
      destruct (Nat.ltb _ _); last done. injection Hcode as <-.
      apply (assigns _ (LoadConstant i) [] stack _ _ eq_refl). apply segment_constant.
    - cbn [emit_expression frame_layout name_count] in Hcode.
      destruct (Nat.ltb _ _); last done. injection Hcode as <-.
      apply (assigns _ (LoadNameLiteral i) [] stack _ _ eq_refl). apply segment_literal.
    - cbn [emit_expression frame_layout name_count] in Hcode.
      destruct (Nat.ltb _ _) eqn:Hin; last done. injection Hcode as <-.
      apply Nat.ltb_lt in Hin.
      destruct (lookup_lt_is_Some_2 _ _ Hin) as [[x spelling] Hi].
      eapply global_services. by eapply name_index.
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      cbn [normalize]. eapply services_splice; first exact (IHx a Ha _ _ _ He).
      intros mid current Hg (v & -> & Hv). eapply services_splice.
      + apply (IHkey c Hc). by eapply grows_embedded.
      + intros after last Hmore (k & -> & Hk).
        apply (assigns _ LookupAttribute [v;k] stack _ _ eq_refl).
        eapply segment_attr; last exact Hk. by eapply grows_stored.
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      cbn [normalize]. eapply services_splice; first exact (IHf a Ha _ _ _ He).
      intros mid current Hg (fv & -> & Hf). eapply services_splice.
      + apply (argument_services args IHargs c Hc). by eapply grows_embedded.
      + intros after last Hmore (vs & Hlen & -> & Hvs).
        rewrite -Hlen. replace (rev vs ++ fv::stack) with (rev (fv::vs) ++ stack)
          by (cbn [rev]; by rewrite -app_assoc).
        apply (assigns _ (InvokeObject (length vs)) (fv::vs) stack _ _ eq_refl).
        eapply segment_call; last exact Hvs. by eapply grows_stored.
    - injection Hcode as <-. apply (assigns _ (LoadScalar z) [] stack _ _ eq_refl). apply segment_scalar.
    - apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
      cbn [normalize]. eapply services_splice; first exact (IH a Ha _ _ _ He).
      intros mid current Hg (v & -> & Hv).
      apply (assigns _ MeasureLength [v] stack _ _ eq_refl). by eapply segment_measure.
    - apply join_code_result in Hcode as (a & b & Ha & [= <-] & ->).
      cbn [normalize]. eapply services_splice; first exact (IH a Ha _ _ _ He).
      intros mid current Hg (v & -> & Hv).
      apply (assigns _ MakeInteger [v] stack _ _ eq_refl). by eapply segment_box.
  Qed.
End Transfer.
