From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Reference Size ExceptionStack.

(* The graph owns the pending reference. A binding may attach further
   resources to its world. Moving the pending reference alone requires
   that the other resources are independent of that indicator. *)
Definition separate_indicator {W Id : Type} {Σ : gFunctors}
    (extra : W -> option Id -> iProp Σ) :=
  ∀ w e, extra w (Some e) ⊣⊢ extra w None.

Section Indicator.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable heap : W -> object_heap Id.
  Variable γ : object_names.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation state := (graph_runtime heap γ id extra).

  Lemma move_pending w e :
    separate_indicator extra -> state w (Some e) ⊣⊢ root γ e ∗ state w None.
  Proof.
    intros Hsep. rewrite /graph_runtime (indicator_transfer _ _ _ (Some e)) Hsep -assoc. done.
  Qed.

  (* Remove only the selected occurrence. Other aliases stay in
     the list and will be released with the rest of the frame. *)
  Lemma split_local xs i e :
    xs !! i = Some e ->
    list_roots γ xs ⊣⊢ root γ e ∗ list_roots γ (take i xs ++ drop (S i) xs).
  Proof.
    intros Hi. rewrite -{1}(take_drop_middle _ _ _ Hi) !list_roots_app list_roots_cons.
    by iSplit; iIntros "H"; iDestruct "H" as "($ & $ & $)".
  Qed.

  Lemma raise_from_locals w xs i e :
    separate_indicator extra -> xs !! i = Some e ->
    list_roots γ xs -∗ state w None ==∗ state w (Some e).
  Proof.
    intros Hsep Hi. rewrite (split_local _ _ _ Hi) (move_pending _ _ Hsep).
    iIntros "[$ Hrest] [Hg $]". iDestruct "Hg" as (rs) "[Hs He]".
    iMod (release_list_roots with "Hs Hrest") as "Hs".
    iModIntro. iExists _. by iFrame.
  Qed.
End Indicator.

(* A handled-exception stack may live in the rest of the runtime.
   Capturing a pending instance leaves the visible handler unchanged.
   A Python-style handler entry would require a separate push. *)
Section Stack.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable heap : W -> object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Variable handlers : W -> handler_stack Id.

  Definition handler_resources w (_ : option Id) :=
    (handler_control η (handlers w) ∗
      [∗ list] slot ∈ handler_slots (handlers w), indicator_root γ id slot)%I.
  Local Notation state := (graph_runtime heap γ id handler_resources).

  Lemma handlers_separate : separate_indicator handler_resources.
  Proof. done. Qed.

  Lemma thread_interpretation w err :
    state w err ⊣⊢ thread_state γ id η (heap w) (handlers w) err.
  Proof. done. Qed.

  Lemma capture_with_handlers w e :
    state w (Some e) ⊣⊢ root γ e ∗ state w None.
  Proof. rewrite !thread_interpretation. apply (take_pending γ id η _ _ (Some e)). Qed.

  Lemma raise_visible w e :
    visible_handler (handlers w) = Some e -> state w None ==∗ state w (Some e).
  Proof. intros Hvis. rewrite !thread_interpretation. by apply reraise_handled. Qed.
End Stack.
