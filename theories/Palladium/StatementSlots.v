From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.

(* Executing a statement produces a local vector even on exceptions.
   [old] is the nearest slot previously bound to the target. The head
   slot holds the latest assigned value, including inner assignments.
   The second output contains precisely the roots to relinquish. *)
Definition write_back {Id} (old : option nat) (slots : list Id) :=
  match slots with
  | [] => ([],[])
  | v :: xs =>
      match old with
      | None => (xs,[v])
      | Some i => match xs !! i with
                  | Some x => (<[i:=v]> xs,[x])
                  | None => (xs,[v])
                  end
      end
  end.

Lemma write_back_at {Id} (xs : list Id) i x v :
  xs !! i = Some x -> write_back (Some i) (v :: xs) = (<[i:=v]> xs,[x]).
Proof. intros H. by rewrite /write_back H. Qed.

Lemma write_back_value {Id} (xs : list Id) i x v :
  xs !! i = Some x ->
  (write_back (Some i) (v :: xs)).1 !! i = Some v.
Proof.
  intros H. rewrite (write_back_at _ _ _ _ H) /=. apply list_lookup_insert_eq.
  by eapply lookup_lt_Some.
Qed.

Lemma write_back_size {Id} old (xs : list Id) :
  length (write_back old xs).1 = pred (length xs).
Proof.
  destruct xs as [|v xs]; first done. destruct old as [i|]; last done.
  rewrite /write_back. destruct (xs !! i); last done. by apply length_insert.
Qed.

Definition local_result Id A E := (list Id * api_result A E)%type.
Definition local_effect W Id A E := list Id -> W -> local_result Id A E -> W -> Prop.
Definition close_slots {Id A E} (old : option nat) (r : local_result Id A E) :
    local_result Id A E := ((write_back old r.1).1,r.2).

Section Resources.
  Context {Id : Type} {Σ : gFunctors}.
  Variable hold : Id -> iProp Σ.
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.

  Lemma slot_exchange xs i x v :
    xs !! i = Some x ->
    hold v ∗ refs xs ⊣⊢ refs (<[i:=v]> xs) ∗ hold x.
  Proof.
    induction xs as [|y ys IH] in i |- *; first by rewrite lookup_nil.
    destruct i as [|i].
    - intros [= ->]. rewrite !big_sepL_cons /=. iSplit; [iIntros "[$ [$ $]]"|iIntros "[[$ $] $]"].
    - intros H. rewrite !big_sepL_cons /=.
      iSplit.
      + iIntros "[Hv [Hy Hr]]". iFrame "Hy". iApply (IH i H). by iFrame.
      + iIntros "[[Hy Hr] Hx]". iFrame "Hy". iApply (IH i H). by iFrame.
  Qed.

  Theorem slot_balance old xs :
    refs xs ⊣⊢ refs (write_back old xs).1 ∗ refs (write_back old xs).2.
  Proof.
    destruct xs as [|v xs]; first by rewrite /= right_id.
    rewrite big_sepL_cons /write_back. destruct old as [i|]; last by rewrite /= right_id comm.
    destruct (xs !! i) as [x|] eqn:Hx; last by rewrite /= right_id comm.
    rewrite (slot_exchange xs i x v Hx). by rewrite /= right_id.
  Qed.
End Resources.
