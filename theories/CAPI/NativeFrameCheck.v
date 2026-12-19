From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeWitness NativeSegment NativeExtension
  NativeReplayBlocks.
From SnakeEyes.CAPI Require Export NativeLocals.

(* Choose argument locations followed by local locations, but initialize
   locals before arguments as required by CallS. Each successful block
   check consumes a fresh allocation ID. *)
Definition check_entry vf vs σ (slots : list loc) :
    checked (λ r : answer runtime_function,
      stable_segment (to_rtexpr (Call (Val vf) (Val <$> vs))) σ (start r.(output)) r.(final)).
Proof.
  destruct (pointer vf) as [[[|p|] a] Hf|]; [exact Rejected|exact Rejected| |exact Rejected].
  destruct (σ.(st_fntbl) !! a) as [fn|] eqn:Hfn; last exact Rejected.
  pose (args := take (length fn.(f_args)) slots).
  pose (rest := drop (length fn.(f_args)) slots).
  pose (locals := take (length fn.(f_local_vars)) rest).
  destruct (values_fit vs fn.(f_args).*2) as [_ Hv|]; last exact Rejected.
  destruct (slots_aligned args fn.(f_args).*2) as [_ Ha|]; last exact Rejected.
  destruct (slots_aligned locals fn.(f_local_vars).*2) as [_ Hl|]; last exact Rejected.
  destruct (stack_slots σ.(st_heap) locals (local_values fn))
    as [hs Hlocals|]; last exact Rejected.
  destruct (stack_slots hs args vs) as [hs' Hargs|]; last exact Rejected.
  refine (Accepted (Answer (installed fn args locals)
    {| st_heap := hs'; st_fntbl := σ.(st_fntbl) |} (drop (length fn.(f_local_vars)) rest)) _).
  subst vf. apply stable_head; first done. cbn [output final].
  intros fs Hsub extra Hsep.
  have Hlookup : fs !! a = Some fn by eapply lookup_weaken.
  destruct (blocks_in_caller _ _ _ _ _ _ Hargs Hsep) as [Hmid Hargs'].
  destruct (blocks_in_caller _ _ _ _ _ _ Hlocals Hmid) as [Hbefore Hlocals'].
  split; first done.
  apply (frame_step a fn vs (with_caller (table_state σ fs) extra)
    args locals (with_heap hs' extra) Hlookup Hv).
  split; first done. split; first done. by exists (with_heap hs extra).
Defined.

Definition check_exit rf v σ (slots : list loc) :
    execution (to_rtstmt rf (Return (Val v))) σ.
Proof.
  destruct (pop_slots σ.(st_heap) rf.(rf_locs)) as [hs Hs|]; last exact Rejected.
  refine (Accepted (Answer v {| st_heap := hs; st_fntbl := σ.(st_fntbl) |} slots) _).
  apply stable_head; first done. intros fs _ extra Hsep.
  destruct (release_in_caller _ _ _ _ _ Hs Hsep) as [Hbefore Hreturn].
  split; first done. apply StmtStep. exact (ReturnS rf (with_caller (table_state σ fs) extra) (with_heap hs extra) v Hreturn).
Defined.

Definition in_call f vs (es : list expr) :=
  Expr (RTCall (of_val f) ((Expr <$> (RTVal <$> vs)) ++ (to_rtexpr <$> es))).

Lemma in_call_end f vs :
  stable_segment (in_call f vs []) = stable_segment (to_rtexpr (Call (Val f) (Val <$> vs))).
Proof. unfold in_call. cbn [to_rtexpr]. by rewrite app_nil_r -!list_fmap_compose. Qed.

Lemma in_call_next f vs e es σ v τ :
  stable_segment (to_rtexpr e) σ (of_val v) τ ->
  stable_segment (in_call f vs (e :: es)) σ (in_call f (vs ++ [v]) es) τ.
Proof.
  intros H. unfold in_call. rewrite !fmap_app -app_assoc.
  exact (stable_inside (ExprCtx (CallRCtx f vs (to_rtexpr <$> es))) _ _ _ _ H).
Qed.

(* Evaluate each argument once. Its successor sees the resulting heap
   and consumes only the remaining slots. *)
Definition expr_runner := ∀ e σ, list loc -> execution (to_rtexpr e) σ.
Definition stmt_runner := ∀ rf s σ, list loc -> execution (to_rtstmt rf s) σ.

Fixpoint check_arguments (run : expr_runner) f vs es σ (slots : list loc) {struct es} :
    checked (λ r : answer (list val), stable_segment (in_call f vs es) σ
      (to_rtexpr (Call (Val f) (Val <$> r.(output)))) r.(final)).
Proof.
  destruct es as [|e es].
  - refine (Accepted (Answer vs σ slots) _). rewrite in_call_end. apply stable_stay.
  - destruct (run e σ slots) as [r Hr|]; last exact Rejected.
    destruct (check_arguments run f (vs ++ [r.(output)]) es r.(final) r.(unused))
      as [rs Hrs|]; last exact Rejected.
    refine (Accepted rs _). eapply stable_follow; last exact Hrs. by apply in_call_next.
Defined.
