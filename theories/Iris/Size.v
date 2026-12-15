From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Length Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference.
Local Open Scope Z_scope.

Section Size.
  Context {Σ : gFunctors} {W O H Slot E : Type}.
  Variable maximum : Z.
  Variable lookup : W -> O -> option Slot.
  Variable missing : O -> W -> E -> W -> Prop.
  Local Notation result := (api_result (length_value maximum) E).
  Variable invoke : Slot -> O -> W -> result -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition generic_size_spec (entry : binding Σ H result) : iProp Σ :=
    unary_spec runtime receiver (length_call maximum lookup missing invoke) entry.

  Lemma run_size_result entry p obj w :
    generic_size_spec entry -∗ receiver p obj -∗ runtime w None -∗
    run entry p (λ out, ∃ after, receiver p obj ∗ runtime after (pending_error out) ∗
       ⌜match out with Returned n => 0 <= length_Z n <= maximum | Raised _ => True end⌝)%I.
  Proof.
    iIntros "Hsize Hp Hw". iApply (run_unary with "Hsize Hp Hw").
    iIntros (out after _) "Hp Hw". iExists after. iFrame.
    iPureIntro. destruct out as [n|]; last done.
    split; [apply length_nonnegative|apply ssize_range].
  Qed.

  Lemma run_size_known_length entry p obj w slot n :
    lookup w obj = Some slot ->
    (forall out after, invoke slot obj w out after -> out = Returned n /\ after = w) ->
    generic_size_spec entry -∗ receiver p obj -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned n⌝ ∗ receiver p obj ∗ runtime w None)%I.
  Proof.
    iIntros (Hslot Hn) "Hsize Hp Hw".
    iApply (run_unary_known _ _ _ _ _ _ _ (Returned n) w with "Hsize Hp Hw").
    intros out after Hcall. apply Hn. eapply known_slot; eassumption.
  Qed.

  Lemma implement_size entry handlers fallback :
    forwards_to_handler runtime receiver lookup handlers fallback entry -∗
    (□ ∀ s, selected_spec runtime receiver lookup (Some s) (invoke s) (handlers s)) -∗
    selected_spec runtime receiver lookup None (missing_action missing) fallback -∗
    generic_size_spec entry.
  Proof. apply implement_dispatch. Qed.
End Size.

Section Tuple.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W Handle Slot E : Type}.
  Variable maximum : Z.
  Variable objects : W -> object_heap Id.
  Variable lookup_class : W -> Id -> option Slot.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable invoke : Slot -> Id -> W -> api_result (length_value maximum) E -> W -> Prop.

  Definition class_lookup w obj :=
    match objects w !! obj with
    | Some (Some d) => lookup_class w (class_id d)
    | _ => None
    end.

  (* A tuple subclass can override __len__. This premise describes the
     effective tuple slot and says nothing about other handlers. *)
  Definition tuple_slot slot :=
    forall w obj d items out after,
      object_at (objects w) obj d -> kind d = TupleItems items ->
      invoke slot obj w out after ->
      exists n, out = Returned n /\ length_Z n = Z.of_nat (length items) /\ after = w.

  Variable γ : object_names.
  Variable exception_object : E -> Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.

  Definition graph_runtime w err : iProp Σ :=
    (graph_state γ exception_object (objects w) err ∗ rest w err)%I.

  Lemma run_tuple_size entry p x w q d items slot :
    kind d = TupleItems items -> lookup_class w (class_id d) = Some slot -> tuple_slot slot ->
    generic_size_spec maximum class_lookup missing invoke graph_runtime receiver entry -∗
    object_fact γ x q d -∗ receiver p x -∗ graph_runtime w None -∗
    run entry p (λ out, (∃ n, ⌜out = Returned n /\ length_Z n = Z.of_nat (length items)⌝) ∗
      object_fact γ x q d ∗ receiver p x ∗ graph_runtime w None)%I.
  Proof.
    iIntros (Hkind Hclass Hslot) "Hsize Hd Hp Hw".
    iAssert ⌜object_at (objects w) x d⌝%I as %Hx.
    { iDestruct "Hw" as "[Hgraph _]". iDestruct "Hgraph" as (roots) "[Hstore _]".
      iApply (object_lookup with "Hstore Hd"). }
    have Hlookup : class_lookup w x = Some slot by rewrite /class_lookup Hx.
    iApply (run_unary with "Hsize Hp Hw"). iIntros (out after Hcall) "Hp Hw".
    destruct (Hslot w x d items out after Hx Hkind (known_slot Hlookup Hcall))
      as (n & -> & Hn & ->).
    iFrame. iExists n. done.
  Qed.
End Tuple.
