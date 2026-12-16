From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine ExpressionCompiler
  FrameControl FrameSteps FrameCompression Segment.

Lemma local_once {W Id E Label A B} (part : participant W Id E Label A B) calls c σ out after :
  local_run part calls c σ out after <->
    ∃ cmd w, move part c σ cmd w ∧
      match cmd with
      | Continue q err => local_run part calls q (w,err) out after
      | Request f xs k => ∃ v mid, calls f xs w v mid ∧
          local_run part calls (restore part k v) (mid,pending v) out after
      | Respond r => r = out ∧ w = after
      end.
Proof.
  split.
  - destruct 1 as [c σ r u H|c σ q u e r z H Hr|c σ f xs k u r mid v z H Hcall Hr].
    + exists (Respond r), u. done.
    + exists (Continue q e), u. done.
    + exists (Request f xs k), u. split; first done. by exists r, mid.
  - intros ([q err|f xs k|r] & w & H & Hnext).
    + by eapply LocalNext.
    + destruct Hnext as (v & mid & Hcall & Hr). by eapply LocalRequest.
    + destruct Hnext as [-> ->]. by apply LocalReply.
Qed.

Section Run.
  Context {W Id Label A B : Type}.
  Variable api : expression_runtime W Id.
  Variable part : participant W Id Id Label A B.
  Variable seg : segment api part.
  Variable calls : positional W Id Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation actual := (replace_calls api calls).
  Local Notation frame := (FrameCode table inputs).
  Local Notation run c := (local_run part calls (embed_code seg c)).
  Variable out : api_result Id Id.
  Variable after : W.

  Lemma segment_step stack code σ :
    let p := Evaluating stack code in
    run (frame p) σ out after <->
      ∃ q τ, expression_step actual table inputs p σ q τ ∧ run (frame q) τ out after.
  Proof.
    intros p. rewrite local_once. split.
    - intros (act & t & H & Hact).
      apply (segment_move seg) in H as ([c err|f xs k|r] & H & ->).
      + have Hmv : compressed_step actual (frame p) σ c (t,err).
        { apply CompressedContinue. by apply frame_independent. }
        destruct (compress_step _ _ _ _ _ _ _ Hmv) as (q & -> & Hq).
        by exists q, (t,err).
      + destruct Hact as (v & mid & Hcall & Hr).
        have Hmv : compressed_step actual (frame p) σ (resume_frame k v) (mid,pending v).
        { eapply CompressedCall; last exact Hcall. by apply frame_independent. }
        cbn [map_command] in Hr. rewrite segment_restore in Hr.
        destruct (compress_step _ _ _ _ _ _ _ Hmv) as (q & Hq & Hstep).
        rewrite Hq in Hr. by exists q, (mid,pending v).
      + inversion H.
    - intros (q & τ & Hstep & Hr).
      apply expand_step in Hstep. inversion Hstep as [c σ' next err t H|c σ' f xs k t v mid H Hcall]; subst.
      + exists (Continue (embed_code seg (frame q)) err), t. split; last done.
        apply (segment_move seg). exists (Continue (frame q) err). split; last done.
        by apply frame_independent in H.
      + exists (Request f xs (embed_save seg k)), t. split.
        * apply (segment_move seg). exists (Request f xs k). split; last done.
          by apply frame_independent in H.
        * exists v, mid. split; first done. rewrite segment_restore. exact Hr.
  Qed.

  Theorem segment_run stack code w :
    run (frame (Evaluating stack code)) (w,None) out after <->
    stack_return actual table inputs Possible code stack w
      (λ r t, run (frame (Complete r)) (t,pending r) out after).
  Proof.
    induction code as [|op code IH] in stack,w |- *; rewrite segment_step.
    - split.
      + intros (q & τ & Hstep & Hrun). inversion Hstep; subst. exact Hrun.
      + destruct stack as [|v [|u vs]]; try done. intros Hrun.
        do 2 eexists. split; [apply ReturnStep|exact Hrun].
    - split.
      + intros (q & τ & Hstep & Hrun). apply invoke_step in Hstep as (r & t & H & -> & ->).
        exists r, t. split; first done. destruct r; last done. by apply IH.
      + intros (r & t & H & Hrun). exists (expression_next stack op code r), (t,pending r).
        split; first by apply InvokeStep. destruct r; last done. by apply IH.
  Qed.
End Run.
