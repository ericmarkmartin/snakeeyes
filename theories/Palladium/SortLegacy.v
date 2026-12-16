From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Named Lowering Expression ExpressionMachine
  ExpressionLower ExpressionFrame FrameCheck FrameChecked OperandSort ExpressionSort
  SortCheck SortServices.

Lemma service_sites_app policy a b :
  service_sites policy (a ++ b) = service_sites policy a ++ service_sites policy b.
Proof.
  induction a as [|op a IH]; first done. cbn [app service_sites].
  by rewrite IH; destruct (needs_service policy op).
Qed.

Lemma services_none_app policy a b :
  service_sites policy (a ++ b) = [] <->
  service_sites policy a = [] ∧ service_sites policy b = [].
Proof. rewrite service_sites_app. split; [apply app_eq_nil|by intros [-> ->]]. Qed.

(* In the old call fragment every local is an object. A scalar may
   appear in the larger language, but using it to produce an object
   would require a service. *)
Section Fragment.
  Context `{EqDecision Name}.
  Variable names : list Name.
  Variable nc nn : nat.
  Local Notation env := ((λ x, (x,RefSort)) <$> names).
  Local Notation infer := (expression_sort env).
  Local Notation emit := (emit_expression (Layout names nc nn)).
  Local Notation sites := (service_sites SharedCalls).

  Lemma object_environment :
    env.*1 = names ∧ env.*2 = replicate (length names) RefSort.
  Proof.
    induction names as [|x xs [Ha Hb]]; first done.
    by rewrite !fmap_cons Ha Hb.
  Qed.

  Definition fragment_agreement e :=
    ∀ code, emit e = Some code ->
      (call_fragment e = true <-> infer e = Some RefSort ∧ sites code = []).

  Lemma fragment_arguments args :
    Forall fragment_agreement args ->
    ∀ code, emit_each emit args = Some code ->
      (forallb call_fragment args = true <->
        sort_each infer args = Some (replicate (length args) RefSort) ∧ sites code = []).
  Proof.
    induction 1 as [|e args He _ IH]; intros code Hcode; first by injection Hcode as <-.
    apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
    cbn [forallb sort_each length replicate].
    rewrite Bool.andb_true_iff (He _ Ha) (IH _ Hb) services_none_app.
    destruct (infer e), (sort_each infer args);
      cbn [mbind option_bind]; naive_solver.
  Qed.

  Theorem fragment_expression e : fragment_agreement e.
  Proof.
    induction e as [name|i|i|i|x name IHx IHname|f args IHf IHargs|z|x IH|x IH]
      using Expr.expression_induction; intros code Hcode.
    - apply fmap_Some in Hcode as (i & Hi & ->).
      destruct object_environment as [Hnames Hvars]. cbn [expression_sort].
      have Hfetch : resolve name env.*1 = Some i by rewrite Hnames.
      rewrite (resolve_fetch _ _ _ Hfetch) Hvars lookup_replicate_2;
        [done|exact (resolve_bound name names i Hi)].
    - cbn [emit_expression] in Hcode. destruct (Nat.ltb _ _); last done.
      by injection Hcode as <-.
    - cbn [emit_expression] in Hcode. destruct (Nat.ltb _ _); last done.
      by injection Hcode as <-.
    - cbn [emit_expression] in Hcode. destruct (Nat.ltb _ _); last done.
      injection Hcode as <-. by split; [|intros [_ H]].
    - apply join_code_result in Hcode as (a & b & _ & Hb & ->).
      apply join_code_result in Hb as (c & d & _ & [= <-] & ->).
      rewrite !services_none_app. by split; [|intros [_ [_ [_ H]]]].
    - apply join_code_result in Hcode as (a & b & Ha & Hb & ->).
      apply join_code_result in Hb as (c & d & Hc & [= <-] & ->).
      cbn [call_fragment expression_sort].
      rewrite Bool.andb_true_iff (IHf _ Ha) (fragment_arguments args IHargs _ Hc)
        !services_none_app.
      destruct (infer f), (sort_each infer args);
        cbn [mbind option_bind sort_result expects replicate]; try naive_solver.
      unfold sort_result. case_bool_decide; naive_solver.
    - split; [done|by intros [H _]].
    - apply join_code_result in Hcode as (a & b & _ & [= <-] & ->).
      rewrite services_none_app. by split; [|intros [_ [_ H]]].
    - apply join_code_result in Hcode as (a & b & _ & [= <-] & ->).
      rewrite services_none_app. by split; [|intros [_ [_ H]]].
  Qed.
  Lemma fragment_result e code :
    emit e = Some code ->
    (call_fragment e = true <->
      check_result (SortLayout (replicate (length names) RefSort) nc nn) code = Some RefSort ∧
      sites code = []).
  Proof.
    intros Hcode. rewrite (fragment_expression e _ Hcode).
    destruct object_environment as [Hnames Hvars].
    pose proof (compiled_expression env nc nn e) as H.
    rewrite /compiles_sort Hnames /typed_layout Hvars in H.
    rewrite /check_result (H _ Hcode []). by destruct (infer e).
  Qed.
End Fragment.

(* Even the converse holds. The compositional checker with no extra
   service sites is precisely the earlier call-only checker. *)
Theorem check_frame_analysis `{EqDecision Name} {Id}
    (body : expression_body Name Id) argc :
  check_frame body argc = true <->
    ∃ code, analyze_frame body argc = Some code ∧ service_sites SharedCalls code = [].
Proof.
  rewrite /check_frame /analyze_frame. case_decide as H.
  - rewrite bool_decide_true; last done. destruct H as [_ ->].
    destruct (body_statement body) as [e]. destruct (lower_return _ _) as [code|] eqn:Hcode;
      last by split; [|intros (? & Hbad & _)].
    rewrite (fragment_result _ _ _ e code Hcode).
    cbn [mbind option_bind]. destruct (check_result _ _) as [[]|]; naive_solver.
  - rewrite bool_decide_false; last done. by split; [|intros (? & Hbad & _)].
Qed.
