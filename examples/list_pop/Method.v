From Stdlib Require Import ZArith List.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language ReturnObject ListPop UpdateTrace NamedTrace.
From SnakeEyes.Examples.ListPop Require Import Operation.

(* A list method whose two operations use the API's world relations.
   A successful read preserves its world. The update can therefore
   determine the selected identity from the same row. A failed
   update includes dropping the temporary with the error pending. *)
Section Selected.
  Context {W Id E : Type}.
  Variable model : slice_model W Id E.
  Variable release : Id -> option E -> W -> W -> Prop.
  Local Notation position xs n := (pop_index (length xs) n).
  Local Notation payload w x := (contents (arrays model) ListPayload w x).

  Definition read_selected (n : Z) x w out after :=
    ∃ xs, payload w x = Some xs ∧ array_read (arrays model) xs w (position xs n) out after.

  Definition delete_selected (n : Z) x w out after :=
    ∃ xs y, payload w x = Some xs ∧ at_index xs (position xs n) = Some y ∧
      remove_at model release x (position xs n) y w out after.

  Variable x : Id.
  Variable n : Z.
  Variable w : W.
  Variable items : list Id.
  Hypothesis Hitems : payload w x = Some items.
  Local Notation i := (position items n).
  Local Notation read := (read_at model x i).
  Local Notation remove := (remove_at model release x i).

  Lemma selected_read out after :
    read_selected n x w out after <-> read w out after.
  Proof.
    split; intros (xs & Hxs & Hget); rewrite Hitems in Hxs; injection Hxs as <-;
      by exists items.
  Qed.

  Lemma selected_delete y mid :
    read w (Returned y) mid ->
    ∀ out after, delete_selected n x mid out after <-> remove y mid out after.
  Proof.
    intros (xs & Hxs & Hget). rewrite Hitems in Hxs. injection Hxs as <-.
    inversion Hget as [y' Hindex|]; subst mid. intros out after.
    split; last by intros Hdelete; exists items, y.
    intros (zs & z & Hzs & Hz & Hdelete). rewrite Hitems in Hzs. injection Hzs as <-.
    have -> : y = z by congruence. done.
  Qed.

  Lemma selected_trace steps out after :
    update_trace read remove w steps out after <->
    update_trace (read_selected n x) (λ _, delete_selected n x) w steps out after.
  Proof.
    split; apply update_trace_incl.
    - intros r next Hr. by apply selected_read.
    - intros y mid Hget r next Hr. by apply (selected_delete y mid Hget).
    - intros r next Hr. by apply selected_read.
    - intros y mid Hget r next Hr. apply selected_read in Hget.
      by apply (selected_delete y mid Hget).
  Qed.

End Selected.

Section Method.
  Context {W Id Slot F : Type}.
  Variable base : runtime_model W Id Slot F.
  Variable model : slice_model W Id Id.
  Variable release : Id -> option Id -> W -> W -> Prop.

  Definition pop_method : runtime_model W Id Slot Z :=
    RuntimeModel (maximum base) (lookup_length base) (missing_length base)
      (invoke_length base) (delete_selected model release) (read_selected model)
      (exception_instance base).

  Variable x : Id.
  Variable n : Z.
  Variable w : W.
  Variable items : list Id.
  Hypothesis Hitems : contents (arrays model) ListPayload w x = Some items.
  Local Notation i := (pop_index (length items) n).
  Local Notation read := (read_at model x i).
  Local Notation remove := (remove_at model release x i).

  Lemma pop_trace_exact steps out after :
    update_trace read remove w steps out after <->
    update_run pop_method n n x w steps (result_status out)
      ((after,result_channel out),pending_error out).
  Proof.
    rewrite update_run_exact. by apply selected_trace.
  Qed.

  Theorem pop_method_exact out after :
    pop_effect model release x i w out after <->
    ∃ steps, update_run pop_method n n x w steps (result_status out)
      ((after,result_channel out),pending_error out).
  Proof.
    rewrite /pop_effect update_erase. split; intros (steps & H); exists steps;
      by apply pop_trace_exact.
  Qed.
End Method.
