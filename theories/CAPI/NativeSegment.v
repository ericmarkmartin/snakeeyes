From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeClosed NativeWitness.

(* Concatenation and contextual closure for finite Caesium paths. A
   segment may begin or end inside a call, including under a suspended
   C caller. *)
Definition advances (e : runtime_expr) (σ : state) (q : runtime_expr) (τ : state) :=
  ∀ K v υ, native_path (plug K q) τ v υ -> native_path (plug K e) σ v υ.

Lemma stay e σ : advances e σ e σ.
Proof. by intros K v υ. Qed.

Lemma follow e σ q τ u t :
  advances e σ q τ -> advances q τ u t -> advances e σ u t.
Proof. intros Hfirst Hsecond K v υ H. by apply Hfirst, Hsecond. Qed.

Lemma inside C e σ q τ :
  advances e σ q τ -> advances (lang_fill_item C e) σ (lang_fill_item C q) τ.
Proof. intros H K v υ. exact (H (C :: K) v υ). Qed.

Lemma head_step e σ q τ :
  runtime_step e σ [] q τ [] -> advances e σ q τ.
Proof. intros H K v υ Hrun. eapply PathStep; last done. by apply under_context. Qed.

Lemma expression e σ q τ :
  expr_step e σ [] q τ [] -> advances (to_rtexpr e) σ q τ.
Proof. intros H. by apply head_step, ExprStep. Qed.

Lemma statement s rf σ q τ :
  stmt_step s rf σ [] q τ [] -> advances (to_rtstmt rf s) σ q τ.
Proof. intros H. by apply head_step, StmtStep. Qed.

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
  checked (λ r : answer val, advances e σ (of_val r.(output)) r.(final)).

Definition resume {e σ q τ} (H : advances e σ q τ) (run : execution q τ) : execution e σ.
Proof.
  destruct run as [r Hr|]; last exact Rejected.
  exact (Accepted r (follow _ _ _ _ _ _ H Hr)).
Defined.

Lemma finished e σ (r : answer val) :
  advances e σ (of_val r.(output)) r.(final) -> native_path e σ r.(output) r.(final).
Proof. intros H. exact (H [] _ _ (PathDone _ _)). Qed.

Definition succeeded {e σ} (run : execution e σ) :=
  if run is Accepted _ _ then true else false.

Lemma witness_path e σ (run : execution e σ) :
  succeeded run = true -> ∃ v τ, native_path e σ v τ.
Proof.
  destruct run as [r Hr|]; last discriminate. intros _. exists r.(output),r.(final).
  by apply finished.
Qed.

Lemma path_table e σ v τ :
  native_path e σ v τ -> τ.(st_fntbl) = σ.(st_fntbl).
Proof.
  induction 1 as [|e σ q ρ v τ Hstep Hpath IH]; first done.
  rewrite IH. destruct Hstep as [K e' q' _ _ H].
  destruct H as [a s o b t fs H | a rf s o b t fs H | s];
    [destruct H | destruct H | ]; done.
Qed.

(* A concrete search can fix every heap byte and allocation record
   without reducing the function table. The latter is invariant. *)
Definition exact_execution {e σ} (run : execution e σ) v h :=
  match run with
  | Accepted r _ => r.(output) = v ∧ st_heap r.(final) = h ∧ r.(unused) = []
  | Rejected => False
  end.

Lemma exact_path e σ (run : execution e σ) v τ :
  exact_execution run v τ.(st_heap) ->
  τ.(st_fntbl) = σ.(st_fntbl) -> native_path e σ v τ.
Proof.
  destruct run as [r Hr|]; last done. intros (Hv & Hheap & _) Htable.
  have Hpath := finished _ _ _ Hr. rewrite Hv in Hpath.
  have Hfn := path_table _ _ _ _ Hpath. rewrite -Htable in Hfn.
  have Hstate : final r = τ.
  { destruct (final r) as [h t], τ as [h' t']. cbn [st_heap st_fntbl] in Hheap,Hfn. by subst. }
  by rewrite Hstate in Hpath.
Qed.
