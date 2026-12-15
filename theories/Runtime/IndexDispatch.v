From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import base tactics.
From SnakeEyes.Runtime Require Import Result Effects Ssize Length Indexed.
Local Open Scope Z_scope.

Inductive index_route := MissingIndex | DirectIndex | ViaLength.

Section Index.
  Context {W O E R : Type} {m : Z}.
  Variable model : sequence_model W O E m.
  Local Notation available := (has_action model).
  Local Notation measured := (has_seq_length model).
  Local Notation measure := (seq_length model).
  Local Notation fail := (missing_action model).

  Definition index_path op x i w :=
    if available op w x then
      if (i <? 0) && measured w x then ViaLength else DirectIndex
    else MissingIndex.

  Definition index_body op x (invoke : Z -> effect W R E) i route : effect W R E :=
    match route with
    | MissingIndex => reject (fail op x)
    | DirectIndex => invoke i
    | ViaLength => chain (measure x) (λ n, invoke (i + length_Z n))
    end.

  Definition dispatch_index op x invoke i : effect W R E :=
    λ w, index_body op x invoke i (index_path op x i w) w.

  Lemma path_length op x i w :
    index_path op x i w = ViaLength <->
    available op w x = true /\ i < 0 /\ measured w x = true.
  Proof.
    rewrite /index_path -Z.ltb_lt. destruct (available op w x), (i <? 0), (measured w x);
      simpl; naive_solver.
  Qed.

  Lemma path_direct op x i w :
    index_path op x i w = DirectIndex <->
    available op w x = true /\ (0 <= i \/ measured w x = false).
  Proof.
    rewrite /index_path -Z.ltb_ge. destruct (available op w x), (i <? 0), (measured w x);
      simpl; naive_solver.
  Qed.

  Lemma index_exact (invoke : O -> Z -> effect W R E) op x i w out after :
    sequence_call measure measured available fail invoke op x w i out after <->
    dispatch_index op x (invoke x) i w out after.
  Proof.
    rewrite /dispatch_index. split.
    - intros Hrun. destruct Hrun as [e last Hnone Hfail|e last Hok Herror|
        index mid out last Hok Hadjust Hcall].
      + rewrite /index_path Hnone. by exists e.
      + inversion Herror as [| |err final Hneg Hlen Hmeasure]; subst.
        rewrite (proj2 (path_length op x i w)) //.
        by exists (Raised e), last.
      + inversion Hadjust as [Hdirect|n final Hneg Hlen Hmeasure|]; subst.
        * by rewrite (proj2 (path_direct op x _ _)).
        * rewrite (proj2 (path_length op x i w)) //. by exists (Returned n), mid.
    - destruct (index_path op x i w) eqn:Hroute.
      + intros (e & -> & Hfail). apply NoItemSlot; last done.
        rewrite /index_path in Hroute. destruct (available op w x); last done.
        destruct ((i <? 0) && measured w x)%bool; discriminate.
      + apply path_direct in Hroute as [Hok Hdirect].
        intros Hstep. eapply ItemSlot; [done|by apply Unadjusted|done].
      + apply path_length in Hroute as (Hok & Hneg & Hlen).
        intros ([n|e] & mid & Hmeasure & Hrest).
        * eapply ItemSlot; [done|eapply Adjusted; eassumption|done].
        * destruct Hrest as [-> ->]. apply AdjustmentError; first done. by apply LengthFailed.
  Qed.

  (* A valid signed index stays representable after the single
     adjustment, even if the adjusted value is still negative. *)
  Lemma adjust_range x w i j after :
    -(m + 1) <= i <= m ->
    adjust measure measured x w i (Returned j) after -> -(m + 1) <= j <= m.
  Proof.
    intros Hi Hstep. inversion Hstep as [|n last Hneg _ _|]; subst; first done.
    have Hbound := ssize_range (length_ssize n).
    have Hnonneg := length_nonnegative _ n.
    rewrite /length_Z. lia.
  Qed.
End Index.
