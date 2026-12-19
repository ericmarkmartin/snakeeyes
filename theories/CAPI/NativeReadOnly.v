From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeLocals NativeRuns NativePaths
  NativeSteps NativeWordSpace NativeReturn NativeFraming NativeReply NativeReclaim.

(* Calls can consume allocation identifiers even when all original
   bytes are restored. Keep this history when another helper runs. *)
Definition read_only base h :=
  extends_heap base h ∧ h.(hs_heap) = base.(hs_heap).

Lemma read_only_self h : heap_state_invariant h -> read_only h h.
Proof. intros H. split; last done. by split; last split. Qed.

Definition read_exit σ (e q : runtime_expr) τ :=
  q = e ∧ ∃ h, τ = entry_state σ h ∧ read_only σ.(st_heap) h.

Definition close_arguments σ h rf :=
  ∀ t, read_only h t -> ∃ out,
    released rf (entry_state σ t) (entry_state σ out) ∧ read_only σ.(st_heap) out.

Section Helper.
  Context {W Id : Type}.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  Variable w : W.
  Variable err : option Id.
  Variable finite : bool.
  Local Notation path := (follows imports w err finite).

  Lemma read_finish σ e h :
    read_only σ.(st_heap) h ->
    path (read_exit σ e) e (entry_state σ h).
  Proof. intros H. apply Finish. by split; last exists h. Qed.

  (* [n] counts eight-byte slots needed by nested calls. The
     argument addresses may be arbitrary in the safety proof. *)
  Lemma read_arguments K a fn vs σ n e :
    σ.(st_fntbl) !! a = Some fn ->
    fn.(f_local_vars) = [] ->
    Forall (λ ly, ly = void*) fn.(f_args).*2 ->
    Forall2 has_layout_val vs fn.(f_args).*2 ->
    heap_state_invariant σ.(st_heap) ->
    (finite = true -> word_space σ.(st_heap) (length vs + n)) ->
    (∀ args hs,
      Forall2 has_layout_loc args fn.(f_args).*2 -> readable args vs hs ->
      extends_heap σ.(st_heap) hs -> (finite = true -> word_space hs n) ->
      close_arguments σ hs (installed fn args []) ->
      path (read_exit σ e) (plug K (start (installed fn args []))) (entry_state σ hs)) ->
    path (read_exit σ e) (plug K (invoke_c a vs)) σ.
  Proof.
    intros Hfn Hl Hlayout Hval Hvalid Hroom Hbody.
    refine (Allocate _ _ _ _ _ K _ _ _ σ (λ h, word_space h n) Hfn Hval _ _).
    - intros H. exact (take_arguments _ _ _ _ Hl Hlayout Hval (Hroom H)).
    - intros args locals hs (Ha & _ & mid & Halloc & Hargs) Hspace.
      rewrite /local_values Hl in Halloc. inversion Halloc; subst.
      destruct (reclaim_nested _ _ _ _ _ Hvalid Hargs Ha Hval)
        as (Hread & Hgrow & Hclose).
      apply Hbody; try done. intros t [Hmore Heq].
      destruct (Hclose _ Hmore Heq) as (out & Hfree & Hbase & Hheap).
      exists out. split; last done. split; last done.
      cbn [installed rf_locs zip]. by rewrite app_nil_r.
  Qed.
End Helper.
