From caesium Require Import notation tactics.
From SnakeEyes.CAPI Require Import NativeMachine NativeFocus NativeRuns NativeStart.

Definition installed (fn : function) (args locals : list loc) :=
  {| rf_fn := subst_function
       (zip (fn.(f_args).*1 ++ fn.(f_local_vars).*1) (val_of_loc <$> (args ++ locals))) fn;
     rf_locs := zip args fn.(f_args).*2 ++ zip locals fn.(f_local_vars).*2 |}.

Definition start (rf : runtime_function) := to_rtstmt rf (Goto rf.(rf_fn).(f_init)).

(* The order of storage allocation is locals followed by arguments.
   The order in rf_locs, used for free_blocks on return, is reversed
   between the two groups. Within each group it stays unchanged. *)
Definition local_values (fn : function) :=
  (λ p, replicate p.2.(ly_size) MPoison) <$> fn.(f_local_vars).

Definition frame_storage (fn : function) vs σ args locals hs :=
  Forall2 has_layout_loc args fn.(f_args).*2 ∧
  Forall2 has_layout_loc locals fn.(f_local_vars).*2 ∧
  ∃ mid, alloc_new_blocks σ.(st_heap) StackAlloc locals (local_values fn) mid ∧
         alloc_new_blocks mid StackAlloc args vs hs.

Lemma frame_step a fn vs σ args locals hs :
  σ.(st_fntbl) !! a = Some fn -> Forall2 has_layout_val vs fn.(f_args).*2 ->
  frame_storage fn vs σ args locals hs ->
  runtime_step (invoke_c a vs) σ [] (start (installed fn args locals)) (entry_state σ hs) [].
Proof.
  intros Hfn Hv (Ha & Hl & mid & Hlocal & Hargs).
  apply ExprStep. unfold start.
  eapply (CallS args locals σ mid hs _ vs (fn_loc a) _ fn); try done.
  - apply val_to_of_loc.
  - by rewrite (Forall2_length _ _ _ Ha) length_fmap.
  - by rewrite (Forall2_length _ _ _ Hl) length_fmap.
Qed.

Lemma frame_inv a fn vs σ q τ :
  σ.(st_fntbl) !! a = Some fn ->
  runtime_step (invoke_c a vs) σ [] q τ [] ->
  (q = AllocFailed ∧ τ = σ) ∨
  ∃ args locals hs, frame_storage fn vs σ args locals hs ∧
    q = start (installed fn args locals) ∧ τ = entry_state σ hs.
Proof.
  intros Hfn Hstep. apply runtime_expr_inv in Hstep.
  inv_expr_step; match goal with H : val_to_loc (val_of_loc _) = _ |- _ =>
    rewrite val_to_of_loc in H end; simplify_eq; last by left.
  right. exists lsa,lsv,hs''. split; last done.
  split; first done. split; first done. by exists hs'.
Qed.
