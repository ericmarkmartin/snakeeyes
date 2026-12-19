From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeClosed NativeTable NativeWitness NativeExtension.

(* Concatenation and contextual closure for finite Caesium paths. A
   segment may begin or end inside a call, including under a suspended
   C caller. *)
Definition advances (e : runtime_expr) (σ : state) (q : runtime_expr) (τ : state) :=
  ∀ extra, separate_from extra τ.(st_heap) ->
    separate_from extra σ.(st_heap) ∧
    ∀ K v υ, native_path (plug K q) (with_caller τ extra) v υ ->
      native_path (plug K e) (with_caller σ extra) v υ.

Lemma stay e σ : advances e σ e σ.
Proof. intros extra H. by split. Qed.

Lemma follow e σ q τ u t :
  advances e σ q τ -> advances q τ u t -> advances e σ u t.
Proof.
  intros Hfirst Hsecond extra Hsep.
  destruct (Hsecond extra Hsep) as [Hmid H2].
  destruct (Hfirst extra Hmid) as [Hbefore H1].
  split; first done. intros K v υ H. by apply H1, H2.
Qed.

Lemma inside C e σ q τ :
  advances e σ q τ -> advances (lang_fill_item C e) σ (lang_fill_item C q) τ.
Proof.
  intros H extra Hsep. destruct (H extra Hsep) as [Hbefore Hrun].
  split; first done. intros K v υ. exact (Hrun (C :: K) v υ).
Qed.

Lemma head_step e σ q τ :
  (∀ extra, separate_from extra τ.(st_heap) ->
    separate_from extra σ.(st_heap) ∧
    runtime_step e (with_caller σ extra) [] q (with_caller τ extra) []) ->
  advances e σ q τ.
Proof.
  intros H extra Hsep. destruct (H extra Hsep) as [Hbefore Hstep].
  split; first done. intros K v υ Hrun. eapply PathStep; last done. by apply under_context.
Qed.

Lemma expression e σ q :
  (∀ extra, expr_step e (with_caller σ extra) [] q (with_caller σ extra) []) ->
  advances (to_rtexpr e) σ q σ.
Proof. intros H. apply head_step. intros extra Hsep. split; first done. by apply ExprStep. Qed.

Lemma statement s rf σ q :
  (∀ extra, stmt_step s rf (with_caller σ extra) [] q (with_caller σ extra) []) ->
  advances (to_rtstmt rf s) σ q σ.
Proof. intros H. apply head_step. intros extra Hsep. split; first done. by apply StmtStep. Qed.

(* The checked evaluator only uses positive function lookups and
   value-preserving memory casts. Its certificates can be replayed
   with more definitions installed. This does not hold for an
   arbitrary Caesium step, for example a table-dependent cast. *)
Definition table_state σ fs := {| st_heap := σ.(st_heap); st_fntbl := fs |}.

Definition stable_segment e σ q τ :=
  τ.(st_fntbl) = σ.(st_fntbl) ∧
  ∀ fs, σ.(st_fntbl) ⊆ fs ->
    advances e (table_state σ fs) q (table_state τ fs).

Lemma original_segment e σ q τ :
  stable_segment e σ q τ -> advances e σ q τ.
Proof.
  destruct σ as [h fs], τ as [k gs]. cbn [stable_segment].
  intros [Htable H]. cbn [st_fntbl] in Htable. subst gs. by apply (H fs).
Qed.

Lemma stable_stay e σ : stable_segment e σ e σ.
Proof. split; first done. intros fs _. apply stay. Qed.

Lemma stable_follow e σ q τ u t :
  stable_segment e σ q τ -> stable_segment q τ u t -> stable_segment e σ u t.
Proof.
  intros [Hτ Hfirst] [Ht Hsecond]. split; first congruence.
  intros fs Hfs. eapply follow; first exact (Hfirst fs Hfs).
  apply Hsecond. by rewrite Hτ.
Qed.

Lemma stable_inside C e σ q τ :
  stable_segment e σ q τ -> stable_segment (lang_fill_item C e) σ (lang_fill_item C q) τ.
Proof.
  intros [Hτ H]. split; first done. intros fs Hfs. by apply inside, H.
Qed.

Lemma stable_head e σ q τ :
  τ.(st_fntbl) = σ.(st_fntbl) ->
  (∀ fs, σ.(st_fntbl) ⊆ fs -> ∀ extra, separate_from extra τ.(st_heap) ->
    separate_from extra σ.(st_heap) ∧
    runtime_step e (with_caller (table_state σ fs) extra) []
      q (with_caller (table_state τ fs) extra) []) ->
  stable_segment e σ q τ.
Proof. intros Htable H. split; first done. intros fs Hfs. by apply head_step, H. Qed.

Lemma stable_expression e σ q :
  (∀ fs extra, expr_step e (with_caller (table_state σ fs) extra) []
    q (with_caller (table_state σ fs) extra) []) ->
  stable_segment (to_rtexpr e) σ q σ.
Proof. intros H. split; first done. intros fs _. by apply expression. Qed.

Lemma stable_statement s rf σ q :
  (∀ fs extra, stmt_step s rf (with_caller (table_state σ fs) extra) []
    q (with_caller (table_state σ fs) extra) []) ->
  stable_segment (to_rtstmt rf s) σ q σ.
Proof. intros H. split; first done. intros fs _. by apply statement. Qed.

Record answer (A : Type) := Answer {
  output : A;
  final : state;
  unused : list loc
}.
Arguments Answer {A} _ _ _.
Arguments output {A} _.
Arguments final {A} _.
Arguments unused {A} _.

Definition execution e σ :=
  checked (λ r : answer val, stable_segment e σ (of_val r.(output)) r.(final)).

Definition resume {e σ q τ} (H : stable_segment e σ q τ) (run : execution q τ) : execution e σ.
Proof.
  destruct run as [r Hr|]; last exact Rejected.
  exact (Accepted r (stable_follow _ _ _ _ _ _ H Hr)).
Defined.

Lemma finished e σ (r : answer val) :
  advances e σ (of_val r.(output)) r.(final) -> native_path e σ r.(output) r.(final).
Proof.
  intros H. destruct (H no_caller (empty_separate _)) as [_ Hrun].
  rewrite !without_caller in Hrun. exact (Hrun [] _ _ (PathDone _ _)).
Qed.

Definition succeeded {e σ} (run : execution e σ) :=
  if run is Accepted _ _ then true else false.

Lemma witness_path e σ (run : execution e σ) :
  succeeded run = true -> ∃ v τ, native_path e σ v τ.
Proof.
  destruct run as [r Hr|]; last discriminate. intros _. exists r.(output),r.(final).
  by apply finished, original_segment.
Qed.

Lemma path_table e σ v τ :
  native_path e σ v τ -> τ.(st_fntbl) = σ.(st_fntbl).
Proof.
  induction 1 as [|e σ q ρ v τ Hstep Hpath IH]; first done.
  rewrite IH. by eapply instruction_table.
Qed.

(* A concrete search can fix every heap byte and allocation record
   without reducing the function table. The latter is invariant. *)
Definition exact_execution {e σ} (run : execution e σ) v h :=
  match run with
  | Accepted r _ => r.(output) = v ∧ st_heap r.(final) = h ∧ r.(unused) = []
  | Rejected => False
  end.

Lemma completed_path e σ v τ :
  advances e σ (of_val v) τ -> native_path e σ v τ.
Proof. exact (finished e σ (Answer v τ [])). Qed.

Lemma exact_stable e σ (run : execution e σ) v τ :
  exact_execution run v τ.(st_heap) ->
  τ.(st_fntbl) = σ.(st_fntbl) -> stable_segment e σ (of_val v) τ.
Proof.
  destruct run as [r Hr|]; last done. intros (Hv & Hheap & _) Htable.
  have Hfn := proj1 Hr. rewrite -Htable in Hfn.
  have Hstate : final r = τ.
  { destruct (final r) as [h t], τ as [h' t']. cbn [st_heap st_fntbl] in Hheap,Hfn. by subst. }
  by rewrite -Hstate -Hv.
Qed.

Lemma exact_segment e σ (run : execution e σ) v τ :
  exact_execution run v τ.(st_heap) ->
  τ.(st_fntbl) = σ.(st_fntbl) -> advances e σ (of_val v) τ.
Proof. intros H Htable. apply original_segment. by eapply exact_stable. Qed.

Lemma exact_path e σ (run : execution e σ) v τ :
  exact_execution run v τ.(st_heap) ->
  τ.(st_fntbl) = σ.(st_fntbl) -> native_path e σ v τ.
Proof. intros H Htable. apply completed_path. by eapply exact_segment. Qed.

Lemma replay_path e σ v τ extra :
  advances e σ (of_val v) τ -> separate_from extra τ.(st_heap) ->
  native_path e (with_caller σ extra) v (with_caller τ extra).
Proof.
  intros H Hsep. destruct (H extra Hsep) as [_ Hrun].
  exact (Hrun [] _ _ (PathDone _ _)).
Qed.
