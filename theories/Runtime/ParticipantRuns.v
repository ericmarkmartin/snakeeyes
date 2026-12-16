From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution.

Section Native.
  Context {W Id E Frame Native A B C D : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable python : participant W Id E Frame A B.
  Variable native : participant W Id E (option Native) C D.
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation run c := (body_run p (inr c)).
  Local Notation signal := (command Id E C D).

  (* Eliminate the shared sum tags once, so a native implementation
     only needs to reason about its own steps and suspended contexts. *)
  Lemma unfold_native c σ out after :
    run c σ out after <->
    ∃ (act : signal) w, move native c σ act w ∧
    match act with
    | Continue next err => run next (w,err) out after
    | Respond r => r = out ∧ w = after
    | Request f xs k => ∃ r mid, call m f xs w r mid ∧
        run (restore native k r) (mid,pending r) out after
    end.
  Proof.
    split.
    - intros Hbody. inversion Hbody as [c' s r u H|c' s qq u err r last H Hnext|
        c' s f xs k u v mid r last H Hcall Hresume]; subst;
        destruct H as ([q err'|g ys slot|reply] & Hstep & Hact); try discriminate.
      + injection Hact as <-. exists (Respond out), after. done.
      + injection Hact as -> ->. exists (Continue q err'), u. done.
      + injection Hact as <- <- ->. exists (Request f xs slot), u. split; [done|by exists v, mid].
    - intros ([q err|f xs k|r] & u & Hstep & H).
      + eapply (BodyNext _ _ _ (inr q) u err); last done. exists (Continue q err). done.
      + destruct H as (v & mid & Hcall & Hnext).
        eapply (BodyCall _ _ _ f xs (inr k) u v mid); [|exact Hcall|exact Hnext].
        exists (Request f xs k). done.
      + destruct H as [-> ->]. constructor. exists (Respond out). done.
  Qed.

  Lemma run_native_next c σ next err u out after :
    move native c σ (Continue next err) u ->
    run next (u,err) out after ->
    run c σ out after.
  Proof. intros H Hnext. apply unfold_native. by exists (Continue next err), u. Qed.

  Lemma run_native_request c σ f xs k u r mid out after :
    move native c σ (Request f xs k) u ->
    call m f xs u r mid ->
    run (restore native k r) (mid,pending r) out after ->
    run c σ out after.
  Proof.
    intros H Hcall Hresume. apply unfold_native. exists (Request f xs k), u.
    split; first done. by exists r, mid.
  Qed.

  Lemma run_native_reply c σ out after :
    move native c σ (Respond out) after ->
    run c σ out after.
  Proof. intros H. apply unfold_native. by exists (Respond out), after. Qed.
End Native.
