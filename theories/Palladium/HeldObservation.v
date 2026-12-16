From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame Block BlockCheck HeldCalls HeldLower PhaseRuns.

Section Observation.
  Context {W Id : Type}.
  Variable invoke : positional W Id Id.
  Variable x : Id.
  Implicit Types (calls : list (Held.request Id)) (saved : list Id)
    (w : W) (post : Held.answer Id Id -> W -> Prop).

  (* Progress must hold at every reachable request. A completed
     alternative can hide an unresponsive suffix if one only checks
     that the combined relation has a result. *)
  Fixpoint responsive calls w :=
    match calls with
    | [] => True
    | (f,xs)::more =>
        (∃ r t, invoke f xs w r t) ∧
        ∀ y t, invoke f xs w (Returned y) t -> responsive more t
    end.

  Theorem observe_possible calls saved w post :
    CallPlan.observe invoke x Possible calls saved w post <->
      ∃ out t, Held.execute invoke x calls saved w out t ∧ post out t.
  Proof.
    induction calls as [|[f xs] more IH] in w,saved |- *; cbn [CallPlan.observe Held.execute].
    - split; [intros H; by exists (saved,Returned x),w|by intros (out & t & (-> & ->) & H)].
    - split.
      + intros ([y|e] & u & Hr & Htail).
        * apply (IH (y::saved) u) in Htail as (out & t & H & Hpost).
          exists out,t. split; last done. by exists (Returned y),u.
        * exists (saved,Raised e),u. split; last done. by exists (Raised e),u.
      + intros (out & t & ([y|e] & u & Hr & Htail) & Hpost).
        * exists (Returned y),u. split; first done. apply (IH (y::saved) u). by exists out,t.
        * destruct Htail as [-> ->]. by exists (Raised e),u.
  Qed.

  Theorem observe_required calls saved w post :
    CallPlan.observe invoke x Required calls saved w post <->
      responsive calls w ∧ ∀ out t, Held.execute invoke x calls saved w out t -> post out t.
  Proof.
    induction calls as [|[f xs] more IH] in w,saved |- *;
      cbn [CallPlan.observe Held.execute responsive].
    - split; [intros Hp; split; first done; by intros _ _ [-> ->]|].
      intros [_ H]. by apply H.
    - split.
      + intros [Hen Hpost]. split.
        * split; first done. intros y u H.
          exact (proj1 (proj1 (IH (y::saved) u) (Hpost _ _ H))).
        * intros out t ([y|e] & u & Hr & Htail).
          -- by apply (proj2 (proj1 (IH (y::saved) u) (Hpost _ _ Hr))).
          -- destruct Htail as [-> ->]. exact (Hpost _ _ Hr).
      + intros [[Hen Hmore] Hpost]. split; first done. intros [y|e] u H.
        * apply (IH (y::saved) u). split; first by eapply Hmore.
          intros out t Htail. apply Hpost. by exists (Returned y),u.
        * apply Hpost. by exists (Raised e),u.
  Qed.
End Observation.

Section Jobs.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable api : expression_runtime W Id.
  Local Notation invoke := (call (stack_semantics p)).
  Variable b : local_block Name Id.
  Variable xs : list Id.
  Variable x : Id.
  Variable calls : list (Held.request Id).
  Local Notation job := (Held.job p x calls []).
  Local Notation finish w out u := (job_finishes job (w,None) out (u,Held.status out)).
  Hypothesis Hapi : call_object api = invoke.
  Hypothesis Hplan : CallPlan.lower b xs = Some (x,calls).

  Theorem plan_possible w post :
    evaluate_block api Possible b xs w post <->
    ∃ out t, finish w out t ∧ post (tagged_exit ObjectValue out.2) t.
  Proof.
    rewrite (CallPlan.lower_checked _ _ _ _ _ _ _ _ Hplan) Hapi observe_possible.
    split.
    - intros (out & t & Hr & Hpost). exists out,t. split; last done.
      apply Held.job_exact. by exists t.
    - intros (out & t & Hr & Hpost). apply Held.job_exact in Hr as (u & Hrun & [= ->]).
      by exists out,u.
  Qed.

  Theorem plan_required w post :
    evaluate_block api Required b xs w post <->
    responsive invoke calls w ∧
    ∀ out t, finish w out t -> post (tagged_exit ObjectValue out.2) t.
  Proof.
    rewrite (CallPlan.lower_checked _ _ _ _ _ _ _ _ Hplan) Hapi observe_required.
    split; intros [Hprog Hpost]; split; try done; intros out t H.
    - apply Held.job_exact in H as (u & Hrun & [= ->]). by apply Hpost.
    - apply Hpost,Held.job_exact. by exists t.
  Qed.
End Jobs.
