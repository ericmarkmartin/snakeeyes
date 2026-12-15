From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources ActionUpdate ReturnObject.

Section Frame.
  Context {Σ : gFunctors} {W Id : Type}.
  Local Notation world := (result_world W Id).
  Implicit Types (Γ : environment Σ W Id) (channel : option Id)
    (s : world) (Q : W -> api_result Id Id -> iProp Σ).

  Definition channel_refinement channel (R : refinement Σ W Id) : refinement Σ world Id :=
    λ s x, (⌜s.2 = channel⌝ ∗ R s.1 x)%I.

  Definition channel_context channel Γ : environment Σ world Id :=
    (λ t, (t.1,channel_refinement channel t.2)) <$> Γ.

  Lemma channel_names channel Γ :
    names (channel_context channel Γ) = names Γ.
  Proof. by rewrite /channel_context /names -list_fmap_compose. Qed.

  Local Lemma channel_cons channel x R Γ s :
    evidence (channel_context channel ((x,R)::Γ)) s ⊣⊢
    (⌜s.2 = channel⌝ ∗ R s.1 x) ∗ evidence (channel_context channel Γ) s.
  Proof. done. Qed.

  Lemma channel_evidence channel Γ s :
    Γ ≠ [] ->
    evidence (channel_context channel Γ) s ⊣⊢ ⌜s.2 = channel⌝ ∗ evidence Γ s.1.
  Proof.
    induction Γ as [|[x R] rest IH]; first done. intros _.
    destruct rest as [|item rest].
    - by rewrite /channel_context /evidence /= !right_id.
    - have Hne : item::rest ≠ [] by done. specialize (IH Hne).
      rewrite channel_cons IH. iSplit.
      + by iIntros "[[$ $] [_ $]]".
      + by iIntros "[%He [$ $]]".
  Qed.

  Definition object_ensures Q : postcondition Σ world Id :=
    λ s status, (∃ r, ⌜decode_object s.2 status = Some r⌝ ∗ Q s.1 r)%I.
End Frame.

Section Resources.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation world := (result_world W Id).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation outgoing := (indicator_root γ (id : Id -> Id)).
  Implicit Types (s : world).

  Definition result_heap s := heap s.1.
  Definition result_extra s err := (extra s.1 err ∗ outgoing s.2)%I.
  Local Notation extended := (graph_runtime result_heap γ id result_extra).

  Lemma channel_graph s err : extended s err ⊣⊢ core s.1 err ∗ outgoing s.2.
  Proof. by rewrite /graph_runtime /result_extra /result_heap assoc. Qed.

  Lemma empty_channel w err : extended (w,None) err ⊣⊢ core w err.
  Proof. by rewrite channel_graph /= right_id. Qed.

  Lemma publish_root w x :
    root γ x -∗ extended (w,None) None ==∗ root γ x ∗ extended (w,Some x) None.
  Proof.
    rewrite empty_channel channel_graph. iIntros "Hx [Hg Hextra]".
    iDestruct "Hg" as (rs) "[Hs He]".
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hy)".
    iModIntro. iFrame "Hx Hy Hextra". iExists _. by iFrame.
  Qed.

  Context `{!ghost_varG Σ (machine_state W Id),
    !ghost_varG Σ (machine_state world Id)}.
  Variable δ : gname.

  (* Existing operation proofs run on the underlying world and leave
     the result channel empty. Their preconditions still govern all
     effects on owned objects and on the pending exception. *)
  Lemma lift_operation {A} (action : Id -> W -> api_result A Id -> W -> Prop)
      Γ x K L :
    Γ ≠ [] ->
    (∀ token, operation_typed γ token heap extra action Γ x K) ->
    (∀ w out, K w out ⊢ L (w,None) out) ->
    operation_typed γ δ result_heap result_extra (before_return action)
      (channel_context None Γ) x L.
  Proof.
    intros Hne Htyped Hpost. apply typed_by_update.
    iIntros ([w channel]) "Hx Hw Htypes".
    iEval (rewrite (channel_evidence _ _ _ Hne)) in "Htypes".
    iDestruct "Htypes" as "[%Hchan Henv]". simpl in Hchan. subst channel.
    iEval (rewrite empty_channel) in "Hw".
    have Hupdate := proj1 (operation_update γ heap extra action Γ x K) Htyped.
    iDestruct (Hupdate w with "Hx Hw Henv") as "[%Hen Hstep]". iSplit.
    { iPureIntro. destruct Hen as (r & after & Hstep). by exists r, (after,None). }
    iIntros (out [after channel] [_ [Hstep Hchan]]). simpl in Hchan. subst channel.
    iMod ("Hstep" $! out after with "[]") as "(Hx & Hw & HK)"; first done.
    iModIntro. rewrite empty_channel. iFrame "Hx Hw". by iApply Hpost.
  Qed.
End Resources.
