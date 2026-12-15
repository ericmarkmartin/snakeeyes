From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity ExceptionStack GILState.
From SnakeEyes.Iris Require Import ExceptionStack.

(* Reuse the suspended-frame algebra. Each frame records the complete
   prior association, the owner including its generation, and the older
   scopes. Two identical public return values can hide distinct frames. *)
Definition scopesΣ (Native T : Type) :=
  handlersΣ (worker_id Native * gil_mode T).

Section Control.
  Context {Native T : Type} `{!ghost_mapG Σ nat (handler_stack (worker_id Native * gil_mode T))}.
  Implicit Types (κ : gname) (worker other : worker_id Native) (ctx prior : auto_context T)
    (t : T) (mode : gil_mode T).

  Definition scope_stack worker ctx :=
    Handlers (Some (worker, association ctx)) ((λ m, Some (worker, m)) <$> prior_modes ctx).

  Definition scope_control κ worker ctx : iProp Σ :=
    handler_control κ (scope_stack worker ctx).

  Definition scope_ticket κ worker prior : iProp Σ :=
    frame_ticket κ (scope_stack worker prior).

  Lemma new_scopes worker mode :
    ⊢ |==> ∃ κ, scope_control κ worker (AutoContext mode []).
  Proof.
    iMod (new_control (E:=worker_id Native * gil_mode T)%type) as (κ) "H".
    iMod (edit_control κ (Handlers None []) (Some (worker,mode)) with "H") as "H".
    iModIntro. by iExists κ.
  Qed.

  Lemma enter_control κ worker ctx t :
    scope_control κ worker ctx ==∗
    scope_control κ worker (entered_scope ctx t) ∗ scope_ticket κ worker ctx.
  Proof. exact (push_control κ (scope_stack worker ctx) (Some (worker,CurrentAssociation t))). Qed.

  Lemma leave_control κ worker ctx t :
    scope_control κ worker (entered_scope ctx t) -∗ scope_ticket κ worker ctx ==∗
    scope_control κ worker ctx.
  Proof. exact (pop_control κ (scope_stack worker ctx) (Some (worker,CurrentAssociation t))). Qed.

  (* A caller can save and later restore the same Python state while
     retaining all outstanding tickets. The scheduler supplies the
     actual detachment/attachment proof. *)
  Lemma edit_association κ worker ctx mode :
    scope_control κ worker ctx ==∗
    scope_control κ worker (AutoContext mode (prior_modes ctx)).
  Proof. exact (edit_control κ (scope_stack worker ctx) (Some (worker, mode))). Qed.

  Lemma distinct_scopes κ worker ctx other prior :
    scope_ticket κ worker ctx -∗ scope_ticket κ other prior -∗
    ⌜length (prior_modes ctx) ≠ length (prior_modes prior)⌝.
  Proof.
    iIntros "Ha Hb". iDestruct (frame_distinct with "Ha Hb") as %Hne.
    by rewrite /scope_stack /= !length_fmap in Hne.
  Qed.

  Lemma ticket_owner κ worker ctx other prior :
    scope_control κ worker ctx -∗ scope_ticket κ other prior -∗
    ⌜worker = other ∧ length (prior_modes prior) < length (prior_modes ctx)⌝.
  Proof.
    iIntros "Hc Ht". iDestruct (frame_suspended with "Hc Ht") as %(younger & Hframes).
    iPureIntro. rewrite /scope_stack /handler_slots /= in Hframes.
    have Hin : Some (other,association prior) ∈
        ((λ m, Some (worker,m)) <$> prior_modes ctx).
    { rewrite Hframes elem_of_app. right. by left. }
    apply list_elem_of_fmap in Hin as (m & [= <- _] & _).
    split; first done. apply (f_equal (@length _)) in Hframes.
    rewrite length_fmap length_app /= length_fmap in Hframes. lia.
  Qed.

  Lemma recorded_modes_injective worker (xs ys : list (gil_mode T)) :
    ((λ m, Some (worker,m)) <$> xs) = ((λ m, Some (worker,m)) <$> ys) -> xs = ys.
  Proof.
    induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys]; try done.
    intros [= -> Heq]. f_equal. by apply IH.
  Qed.

  Lemma innermost_ticket κ worker ctx t other prior :
    length (prior_modes ctx) = length (prior_modes prior) ->
    scope_control κ worker (entered_scope ctx t) -∗ scope_ticket κ other prior -∗
    ⌜worker = other ∧ ctx = prior⌝.
  Proof.
    iIntros (Hdepth) "Hc Ht".
    iDestruct (frame_suspended with "Hc Ht") as %(younger & Hframes).
    iPureIntro. rewrite /scope_stack /entered_scope /handler_slots /= in Hframes.
    have Hlen := f_equal (@length _) Hframes. rewrite length_app /= !length_fmap in Hlen.
    destruct younger as [|slot younger]; last by simpl in Hlen; lia.
    simpl in Hframes. injection Hframes as -> Hmode Hrest. split; first done.
    apply recorded_modes_injective in Hrest.
    destruct ctx, prior. simpl in *. congruence.
  Qed.
End Control.
