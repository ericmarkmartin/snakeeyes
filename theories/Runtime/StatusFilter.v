From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects ExceptionFilter EffectProgram.

Section Status.
  Context {W E : Type}.
  Variable matches : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Variable step : effect W unit E.

  (* Reuse optional lookup's classifier and clearing protocol. A
     handled miss and a successful update both return unit. *)
  Definition silence := chain (catch_missing matches clear step) (λ _,succeed tt).

  Lemma silenced s t :
    silence s (Returned tt) t ↔
      step s (Returned tt) t ∨ (∃ e u,step s (Raised e) u ∧ matches e = true ∧ clear e u t).
  Proof.
    unfold silence. rewrite chain_returned. split.
    - intros ([[]|] & u & H & _ & ->).
      + left. by apply capture_found in H.
      + right. by apply capture_absent in H.
    - intros [H|H].
      + exists (Some tt),t. split; [by apply capture_found|done].
      + exists None,t. split; [by apply capture_absent|done].
  Qed.

  Lemma forwarded s e t :
    silence s (Raised e) t ↔ step s (Raised e) t ∧ matches e = false.
  Proof.
    unfold silence. rewrite chain_raised capture_error.
    split; [intros [H|(_ & _ & _ & H & _)]; [done|discriminate]|by left].
  Qed.

  Lemma silence_iff s final after :
    silence s final after ↔ ∃ out u, step s out u ∧
      match out with
      | Returned _ => final = Returned tt ∧ after = u
      | Raised e => if matches e then final = Returned tt ∧ clear e u after
                    else final = Raised e ∧ after = u
      end.
  Proof.
    split.
    - destruct final as [[]|e].
      + rewrite silenced. intros [H|(e & u & H & Hm & Hclear)].
        * by exists (Returned tt),after.
        * exists (Raised e),u. by rewrite Hm.
      + rewrite forwarded. intros [H Hm]. exists (Raised e),after. by rewrite Hm.
    - intros ([[]|e] & u & H & Hstep).
      + destruct Hstep as [-> ->]. apply silenced. by left.
      + destruct (matches e) eqn:Hm.
        * destruct Hstep as [-> Hc]. apply silenced. right. by exists e,u.
        * destruct Hstep as [-> ->]. by apply forwarded.
  Qed.
End Status.

Section Runner.
  Context {W E : Type}.
  Variable matches : E -> bool.
  Variable dismiss : E -> W -> W.
  Local Notation clear := (λ e s t,t = dismiss e s).

  Definition run_filter (f : program W unit E) :=
    EffectProgram.bind (attempt matches dismiss f) (λ _,ret tt).

  Lemma filter_ok step f :
    implements step f -> implements (silence matches clear step) (run_filter f).
  Proof. intros Hf. apply bind_ok; [by apply attempt_ok|intros; apply ret_ok]. Qed.
End Runner.
