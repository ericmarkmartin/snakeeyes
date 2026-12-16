From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine.

(* Identities can occur at any number of positions. Scalars do not
   occur in the root ledger. A pending exception contributes a root
   even if some operand already refers to the same object. *)
Definition value_roots {Id} (v : datum Id) :=
  match v with ObjectValue x => [x] | ScalarValue _ => [] end.
Fixpoint stack_roots {Id} (stack : list (datum Id)) : list Id :=
  match stack with [] => [] | v :: vs => value_roots v ++ stack_roots vs end.
Definition result_roots {Id} (out : expression_result Id) :=
  match out with Returned v => value_roots v | Raised e => [e] end.
Definition input_roots {Id} (table : pools Id) inputs :=
  pool_roots table ++ stack_roots inputs.
Definition active_roots {Id} (table : pools Id) inputs stack :=
  stack_roots stack ++ input_roots table inputs.

Lemma stack_roots_app {Id} (vs rest : list (datum Id)) :
  stack_roots (vs ++ rest) = stack_roots vs ++ stack_roots rest.
Proof. induction vs; first done. simpl. by rewrite IHvs app_assoc. Qed.

Lemma stack_roots_member {Id} (vs : list (datum Id)) i v x :
  vs !! i = Some v -> x ∈ value_roots v -> x ∈ stack_roots vs.
Proof.
  intros Hi Hx. apply list_elem_of_lookup_2 in Hi.
  induction vs as [|y vs IH]; first by apply not_elem_of_nil in Hi.
  rewrite elem_of_cons in Hi. simpl. apply elem_of_app.
  destruct Hi as [->|Hin]; [by left|by right; apply IH].
Qed.

(* A runtime may track its precise private roots, or hide them by
   ignoring the multiset argument. The policy can also hold a table,
   tracing resources, object facts, or evidence for native entries. *)
Definition root_policy (Σ : gFunctors) W Id `{Countable Id} :=
  W -> option Id -> gmultiset Id -> iProp Σ.

Section Protocol.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Implicit Types (held : list Id) (w : W) (err : option Id).

  Definition protected_frame held w err :=
    ((∃ outside, object_store γ (heap w) (outside ⊎ list_to_set_disj held) ∗
      policy w err outside) ∗ list_roots γ held)%I.

  Lemma protected_live held w err :
    protected_frame held w err -∗ ⌜heap_closed (heap w) ∧ Forall (live (heap w)) held⌝.
  Proof.
    iIntros "[H Hrefs]". iDestruct "H" as (rs) "[Hstore _]".
    iDestruct (store_closed with "Hstore") as %Hclosed. iSplit; first done.
    by iApply (list_roots_live with "Hstore Hrefs").
  Qed.

  Lemma acquire_temporaries new held w err :
    Forall (live (heap w)) new ->
    protected_frame held w err ==∗ protected_frame (new ++ held) w err.
  Proof.
    iIntros (Hlive) "[H Hrefs]". iDestruct "H" as (rs) "[Hstore Hp]".
    iMod (acquire_list_roots _ _ _ new Hlive with "Hstore") as "[Hstore Hnew]".
    iModIntro. rewrite /protected_frame list_roots_app. iFrame "Hnew Hrefs".
    iExists rs. rewrite list_to_set_disj_app (comm_L _ (list_to_set_disj new)) assoc_L.
    by iFrame.
  Qed.

  (* Logically drop only the consumed stack entries. The semantics
     treats this as root removal. A runtime that runs finalizers at
     this point must account for their effects in its operation. *)
  Lemma release_temporaries keep release held w err :
    protected_frame (keep ++ release ++ held) w err ==∗ protected_frame (keep ++ held) w err.
  Proof.
    rewrite /protected_frame !list_roots_app.
    iIntros "[H (Hkeep & Hrelease & Hrefs)]". iDestruct "H" as (rs) "[Hstore Hp]".
    iMod (release_list_roots with "Hstore Hrelease") as "Hstore".
    iModIntro. iFrame "Hkeep Hrefs". iExists rs. iFrame "Hp".
    rewrite !list_to_set_disj_app.
    replace ((rs ⊎ (list_to_set_disj keep ⊎ (list_to_set_disj release ⊎ list_to_set_disj held)))
      ∖ list_to_set_disj release) with
      (rs ⊎ (list_to_set_disj keep ⊎ list_to_set_disj held)) by multiset_solver.
    done.
  Qed.

  (* This is a total, all-successors contract for one call at w.
     The operation returns its own reference before any input loan
     expires. Separate occurrences may denote the same identity. *)
  Definition supports_expression held w (action : effect W (datum Id) Id) :=
    (protected_frame held w None -∗ |==>
      ⌜∃ out after, action w out after⌝ ∗
      ∀ out after, ⌜action w out after⌝ ==∗
        protected_frame (result_roots out ++ held) after (pending out))%I.

  Lemma supports_exact held w action out after :
    effect_at action w out after ->
    (protected_frame held w None ==∗
      protected_frame (result_roots out ++ held) after (pending out)) -∗
    supports_expression held w action.
  Proof.
    iIntros (Hexact) "Hupdate H". iModIntro. iSplit.
    - iPureIntro. exists out, after. by apply Hexact.
    - iIntros (r next Hr). apply Hexact in Hr as [-> ->]. by iApply "Hupdate".
  Qed.

  Lemma supports_value held w v :
    (∀ x, x ∈ value_roots v -> x ∈ held) ->
    ⊢ supports_expression held w (succeed v).
  Proof.
    intros Hin. iApply (supports_exact held w _ (Returned v) w); first by intros.
    iIntros "H". iDestruct (protected_live with "H") as %[_ Hlive].
    iApply (acquire_temporaries with "H").
    apply Forall_forall. intros x Hx. eapply Forall_forall; [exact Hlive|by apply Hin].
  Qed.

  Lemma supports_input table inputs stack w i v :
    inputs !! i = Some v ->
    ⊢ supports_expression (active_roots table inputs stack) w (option_effect (inputs !! i)).
  Proof.
    intros Hi. rewrite Hi. apply supports_value. intros x Hx.
    apply elem_of_app. right. apply elem_of_app. right. by eapply stack_roots_member.
  Qed.

  Lemma supports_constant table inputs stack w i x :
    constants table !! i = Some x ->
    ⊢ supports_expression (active_roots table inputs stack) w
      (option_effect (ObjectValue <$> constants table !! i)).
  Proof.
    intros Hi. rewrite Hi. apply supports_value. intros y Hy.
    apply list_elem_of_singleton in Hy as ->. apply elem_of_app. right.
    apply elem_of_app. left. apply elem_of_app. left. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma supports_name table inputs stack w i x :
    name_ids (name_literals table) !! i = Some x ->
    ⊢ supports_expression (active_roots table inputs stack) w
      (option_effect (ObjectValue <$> name_ids (name_literals table) !! i)).
  Proof.
    intros Hi. rewrite Hi. apply supports_value. intros y Hy.
    apply list_elem_of_singleton in Hy as ->. apply elem_of_app. right.
    apply elem_of_app. left. apply elem_of_app. right. by eapply list_elem_of_lookup_2.
  Qed.
End Protocol.
