From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeSteps NativeCells NativeRead.

(* Arguments that load a private slot or use a literal. Their
   reads take both Caesium steps in source order. Once complete,
   the original heap and every enclosing context are restored. *)
Inductive input_value (h : heap_state) : expr -> val -> Prop :=
| InputLiteral v : input_value h (Val v) v
| InputLoad ot l v :
    has_layout_val v (ot_layout ot) ->
    has_layout_loc l (ot_layout ot) ->
    mem_cast_id v ot ->
    stack_bytes l v 0 h.(hs_heap) ->
    input_value h (Deref Na1Ord ot true (Val (val_of_loc l))) v.

Lemma input_pointer h l p :
  has_layout_loc l (ot_layout PtrOp) ->
  stack_bytes l (val_of_loc p) 0 h.(hs_heap) ->
  input_value h (Deref Na1Ord PtrOp true (Val (val_of_loc l))) (val_of_loc p).
Proof. intros Hl Hb. by constructor; [apply val_of_loc_n_length| |apply mem_cast_id_loc|]. Qed.

Lemma input_zero h l it :
  has_layout_loc l (it_layout it) ->
  stack_bytes l (i2v 0 it) 0 h.(hs_heap) ->
  input_value h (Deref Na1Ord (IntOp it) true (Val (val_of_loc l))) (i2v 0 it).
Proof.
  intros Hl Hb. apply InputLoad; [apply i2v_length|done| |done].
  apply (mem_cast_id_int _ _ 0). exact (i2v_bool_Some false it).
Qed.

Definition reading_arguments a (vs : list val) es :=
  Expr (RTCall (of_val (val_of_loc (fn_loc a))) ((Expr <$> (RTVal <$> vs)) ++ (to_rtexpr <$> es))).

Section Arguments.
  Context {W Id : Type}.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable w : W.
  Variable err : option Id.
  Local Notation steps := (proceeds imports w err).

  Lemma argument_steps K a σ es xs vs q τ :
    Forall2 (input_value σ.(st_heap)) es xs ->
    steps (plug K (invoke_c a (vs ++ xs))) σ q τ ->
    steps (plug K (reading_arguments a vs es)) σ q τ.
  Proof.
    intros H. revert vs. induction H as [|e v es xs Hv Hvs IH]; intros vs Hnext.
    - rewrite app_nil_r in Hnext. unfold reading_arguments. rewrite fmap_nil app_nil_r.
      unfold invoke_c in Hnext. cbn [to_rtexpr] in Hnext.
      rewrite -list_fmap_compose in Hnext. rewrite -list_fmap_compose. done.
    - replace (vs ++ v :: xs) with ((vs ++ [v]) ++ xs) in Hnext by by rewrite -app_assoc.
      specialize (IH (vs ++ [v]) Hnext).
      unfold reading_arguments in IH. rewrite !fmap_app -app_assoc in IH.
      destruct Hv as [v|ot l v Hv Hl Hcast Hb]; first done.
      exact (read_value_in imports w err (ExprCtx (CallRCtx (val_of_loc (fn_loc a)) vs
        (to_rtexpr <$> es)) :: K) _ _ _ _ σ _ _ Hv Hl Hcast Hb IH).
  Qed.

  Lemma load_arguments K a σ es xs q τ :
    Forall2 (input_value σ.(st_heap)) es xs ->
    steps (plug K (invoke_c a xs)) σ q τ ->
    steps (plug K (to_rtexpr (Call (Val (fn_loc a)) es))) σ q τ.
  Proof. intros H Hnext. exact (argument_steps K a σ es xs [] q τ H Hnext). Qed.
End Arguments.
