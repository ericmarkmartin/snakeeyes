From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram.

(* Temporarily move the pending exception into a saved occurrence.
   Cleanup starts with a clear indicator and may invoke arbitrary code.
   Finishing consumes the saved reference on either cleanup result. *)
Section Cleanup.
  Context {W E : Type}.
  Variable save : E -> W -> W -> Prop.
  Variable cleanup : effect W unit E.
  Variable finish : E -> option E -> W -> E -> W -> Prop.

  Definition preserve old w e t :=
    ∃ entered result middle,
      save old w entered ∧ cleanup entered result middle ∧
      finish old (pending result) middle e t.
End Cleanup.

Section Simple.
  Context {W E : Type}.
  Variable cleanup : effect W unit E.
  Variable combine : E -> E -> W -> E -> W -> Prop.

  Definition restore old (err : option E) (s : W) (e : E) (t : W) :=
    match err with
    | None => e = old ∧ t = s
    | Some other => combine old other s e t
    end.

  Definition recovering := preserve (λ _ s u,u = s) cleanup restore.

  Lemma recover_iff old s e t :
    recovering old s e t ↔
      (cleanup s (Returned tt) t ∧ e = old) ∨
      (∃ other u,cleanup s (Raised other) u ∧ combine old other u e t).
  Proof.
    split.
    - intros (v & [[]|other] & u & -> & Hrun & Hfinish).
      + destruct Hfinish as [-> ->]. by left.
      + right. by exists other,u.
    - intros [[Hrun ->]|(other & u & Hrun & Hmerge)].
      + by exists s,(Returned tt),t.
      + by exists s,(Raised other),u.
  Qed.

  Definition resume (merge : E -> E -> W -> E * W) old err s :=
    match err with None => (old,s) | Some other => merge old other s end.

  Definition run_recovery (f : program W unit E) merge old s :=
    resume merge old (pending (f s).1) (f s).2.

  Theorem recovery_ok f merge :
    implements cleanup f ->
    (∀ old other s e t,combine old other s e t ↔ reported (merge old other) s e t) ->
    ∀ old s e t,recovering old s e t ↔ reported (run_recovery f merge old) s e t.
  Proof.
    intros Hf Hmerge old s e t. rewrite recover_iff /reported /run_recovery.
    have Hstep := Hf s. destruct (f s) as [[[]|other] u]; simpl in *.
    - split.
      + intros [[Hr ->]|(x & v & Hr & _)].
        * by apply Hstep in Hr as [_ ->].
        * by apply Hstep in Hr as [[=] _].
      + intros [-> ->]. left. split; [by apply Hstep|done].
    - split.
      + intros [[Hr _]|(x & v & Hr & Hc)].
        * by apply Hstep in Hr as [[=] _].
        * apply Hstep in Hr as [[= ->] ->]. by apply Hmerge in Hc.
      + intros [-> ->]. right. exists other,u. split; [by apply Hstep|by apply Hmerge].
  Qed.
End Simple.
