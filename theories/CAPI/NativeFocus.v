From caesium Require Import notation tactics.
From SnakeEyes.CAPI Require Import NativeMachine.

(* A head may be reducible in a different state. In particular a call
   to a missing import has a unique focus, even though its instruction
   has no ordinary Caesium successor in the current function table. *)
Definition head (e : runtime_expr) :=
  ∃ σ next τ, runtime_step e σ [] next τ [].

Lemma head_invoke a vs : head (invoke_c a vs).
Proof.
  pose (fn := {| f_args := (λ v : val, (""%string, Layout (length v) 0)) <$> vs;
                 f_local_vars := []; f_code := ∅; f_init := ""%string |}).
  pose (σ := {| st_heap := {| hs_heap := ∅; hs_allocs := ∅ |};
                st_fntbl := {[a := fn]} |}).
  exists σ, AllocFailed, σ.
  apply ExprStep. eapply (CallFailS _ _ _ (fn_loc a) fn a).
  - apply val_to_of_loc.
  - done.
  - unfold σ. cbn [st_fntbl]. rewrite lookup_singleton. by case_decide.
  - unfold fn. cbn [f_args]. clear σ fn. induction vs; simpl; by constructor.
Qed.

Lemma head_nonvalue e : head e -> to_val e = None.
Proof.
  intros (σ & next & τ & H). exact (@ectx_language.val_base_stuck c_ectx_lang _ _ _ _ _ _ H).
Qed.

Lemma unique_head K J e q :
  head e -> head q -> plug K e = plug J q -> K = J ∧ e = q.
Proof.
  intros He Hq Heq. pose proof (head_nonvalue _ Hq) as Hval.
  pose proof (head_nonvalue _ He) as Heval.
  destruct He as (σ & next & τ & H), Hq as (s & other & t & G).
  destruct (@ectx_language.step_by_val c_ectx_lang J K q e σ [] next τ []
    (eq_sym Heq) Hval H) as [L ->].
  change (plug (L ++ J) e = plug J q) in Heq.
  unfold plug in Heq. rewrite fill_app in Heq.
  apply (@ectx_language.fill_inj c_ectx_lang J) in Heq.
  subst q. destruct (@ectx_language.base_ctx_step_val c_ectx_lang L e s [] other t [] G)
    as [[v Hv] | ->]; last done.
  change (to_val e = Some v) in Hv. congruence.
Qed.

Lemma invoke_unique K J a b vs ws :
  plug K (invoke_c a vs) = plug J (invoke_c b ws) ->
  K = J ∧ a = b ∧ vs = ws.
Proof.
  intros H. apply (unique_head _ _ _ _ (head_invoke _ _) (head_invoke _ _)) in H.
  destruct H as [-> H]. unfold invoke_c in H. apply (inj to_rtexpr) in H.
  have Hvs := f_equal (λ e, if e is Call _ args then args else []) H.
  cbn in Hvs. have -> : a = b by injection H.
  clear H. repeat split. revert ws Hvs. induction vs as [|v vs IH]; destruct ws; simpl; try congruence.
  intros [= -> Hin]. by rewrite (IH _ Hin).
Qed.

Lemma focus_step K e σ next τ :
  head e -> c_step (plug K e) σ next τ ->
  ∃ q, next = plug K q ∧ runtime_step e σ [] q τ [].
Proof.
  intros He [J q r Heq -> Hstep].
  destruct (unique_head K J e q He ltac:(by exists σ,r,τ) Heq) as [-> ->].
  by exists r.
Qed.

Lemma runtime_expr_inv e σ next τ :
  runtime_step (to_rtexpr e) σ [] next τ [] -> expr_step e σ [] next τ [].
Proof.
  intros H. inversion H as [q|p rf|]; subst.
  - simplify_eq. done.
  - destruct e; discriminate.
  - destruct e; discriminate.
Qed.

Lemma runtime_stmt_inv rf p σ next τ :
  runtime_step (to_rtstmt rf p) σ [] next τ [] -> stmt_step p rf σ [] next τ [].
Proof.
  intros H. inversion H as [e|q rf'|]; subst.
  - destruct e; discriminate.
  - have Hq : to_rtstmt rf q = to_rtstmt rf p by unfold to_rtstmt; f_equal.
    apply (inj2 to_rtstmt) in Hq as [_ ->]. done.
Qed.

Lemma external_irreducible K a vs σ next τ :
  σ.(st_fntbl) !! a = None ->
  c_step (plug K (invoke_c a vs)) σ next τ -> False.
Proof.
  intros Hmissing Hstep.
  destruct (focus_step _ _ _ _ _ (head_invoke _ _) Hstep) as (q & -> & H).
  apply runtime_expr_inv in H. inv_expr_step; match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
    rewrite val_to_of_loc in H end; simplify_eq.
Qed.
