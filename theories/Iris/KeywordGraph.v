From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Tracing Text EffectProgram
  KeywordRun KeywordEdit KeywordHeap.
From SnakeEyes.Iris Require Import Contract Ownership Tracing TracingUpdates MethodGraph
  CountedGraph OperatorPhase CursorState KeywordFlow KeywordRun.

(* Collection depends on the surrounding roots. A policy specifies
   the graph, persistent observations and exact base multiset for one
   invocation. The parser holds at most one additional root. *)
Record policy (Σ : gFunctors) := Policy {
  graph : scene -> object_heap nat;
  fixed : gmultiset nat;
  evidence : scene -> iProp Σ
}.
Arguments Policy {Σ} _ _ _.
Arguments graph {Σ} _.
Arguments fixed {Σ} _.
Arguments evidence {Σ} _.

Inductive phase := Pending (err : option nat) | Temporary (x : nat).
Definition contents kind :=
  match kind with Pending err => err | Temporary x => Some x end.

Definition lookup_program := (text -> program scene (option nat) nat)%type.
Definition scanner (check : lookup_program) : machine scene nat nat :=
  Machine check (publish model) (drop model) (abort model).
Definition correct (check : lookup_program) :=
  forall key w, let pair := check key w in
    change w pair.2 /\ available pair.2 pair.1.

Section State.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable cfg : policy Σ.

  Definition valid_policy :=
    (forall w x, live (heap w) x -> live (graph cfg w) x) /\
    (forall event w, graph cfg (note event w) = graph cfg w /\
                     evidence cfg (note event w) = evidence cfg w) /\
    (forall w after, change w after ->
      tracing_state γ (graph cfg w) (fixed cfg) -∗ evidence cfg w ==∗
      tracing_state γ (graph cfg after) (fixed cfg) ∗ evidence cfg after).

  Definition state w kind :=
    (tracing_state γ (graph cfg w) (with_indicator (fixed cfg) (contents kind)) ∗
     ghost_var η 1 (w,kind) ∗ accepted_ref (root γ) (contents kind) ∗ evidence cfg w)%I.

  Definition runtime w err := state w (Pending err).
  Definition held w x := state w (Temporary x).

  Lemma acquire w after kind :
    valid_policy -> change w after ->
    (forall x, contents kind = Some x -> live (heap after) x) ->
    runtime w None ==∗ state after kind.
  Proof.
    iIntros ((Hincl & _ & Hedit) Hchange Hlive) "(Hs & Hv & _ & Hdead)".
    iMod (Hedit _ _ Hchange with "Hs Hdead") as "[Hs Hdead]".
    iMod (ghost_var_update (after,kind) with "Hv") as "Hv".
    rewrite /state. iFrame "Hv Hdead".
    destruct (contents kind) as [x|] eqn:Hkind; last by iFrame.
    iApply (traced_root _ _ _ _ (Hincl _ x (Hlive x eq_refl)) with "Hs").
  Qed.

  Lemma publish w x :
    valid_policy -> held w x ==∗ held (note (Store x) w) x.
  Proof.
    iIntros ((_ & Hnote & _)) "(Hs & Hv & Hx & Hd)".
    iMod (ghost_var_update (note (Store x) w,Temporary x) with "Hv") as "Hv".
    destruct (Hnote (Store x) w) as [Hg He]. rewrite /held /state Hg He. by iFrame.
  Qed.

  Lemma discard w x :
    valid_policy -> held w x ==∗ runtime (note (Drop x) w) None.
  Proof.
    iIntros ((_ & Hnote & _)) "(Hs & Hv & Hx & Hd)".
    iMod (traced_drop γ (graph cfg w) (fixed cfg) x with "Hs Hx") as "Hs".
    iMod (ghost_var_update (note (Drop x) w,Pending None) with "Hv") as "Hv".
    destruct (Hnote (Drop x) w) as [Hg He]. rewrite /runtime /state Hg He. by iFrame.
  Qed.

  Lemma fetch_update check key w :
    valid_policy -> correct check ->
    let answer := check key w in
    runtime w None ==∗ acquired runtime held answer.2 answer.1.
  Proof.
    intros Hcfg Hcheck. destruct (Hcheck key w) as [Hchange Hlive].
    destruct (check key w) as [[[x|]|e] after]; intros answer;
      iApply (acquire w after _ Hcfg Hchange);
      intros v Hv; try discriminate; by injection Hv as <-.
  Qed.

  Context `{!ghost_varG Σ (cursor_cell nat)}.
  Lemma services_ready check :
    valid_policy -> correct check ->
    updates (scanner check) runtime handle (λ saved,Some saved.2) held (λ x, x = first).
  Proof.
    intros Hcfg Hcheck. rewrite /updates. split; [|split; [|split; [|split]]].
    - intros x w ->. iApply (acquire w w _ Hcfg); first done.
      intros v [= <-]. apply source_live.
    - intros key w. apply fetch_update; done.
    - iIntros (x w p v) "Hx Hp". iMod (publish w x Hcfg with "Hx") as "Hx".
      iPoseProof (store_at p (inr v) (inr (Some x)) (λ _,handle p (Some x))
        with "Hp []") as "H"; first by iIntros "$".
      iMod (CursorState.realize_store _ _ with "H") as (_) "Hp". by iFrame.
    - intros x w. exact (discard w x Hcfg).
    - intros why w.
      iApply (acquire w (note (ReportError why) w) _ Hcfg); first done.
      intros v [= <-]. apply type_live.
  Qed.
End State.
