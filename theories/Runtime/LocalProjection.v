From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants OpenExecution.

(* An observer may forget private implementation state. The relation
   on that state must compose across a nested call and its continuation.
   For instance, existing allocations can survive while the provenance
   table acquires fresh records. *)
Section Projection.
  Context {W V Id E Label C K : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable stable : V -> V -> Prop.
  Variable calls : positional W Id E.

  Definition projected : positional V Id E :=
    λ f xs v out t, valid v -> calls f xs (view v) out (view t) ∧ stable v t.

  Hypothesis Hvalid : ∀ v t, valid v -> stable v t -> valid t.
  Hypothesis Htrans : ∀ v u t, stable v u -> stable u t -> stable v t.
  Variable concrete : participant V Id E Label C K.
  Variable abstract : participant W Id E Label C K.
  Hypothesis Hrestore : ∀ k r, restore concrete k r = restore abstract k r.
  Hypothesis Hmove : ∀ c v err op t, valid v ->
    move concrete c (v,err) op t ->
    move abstract c (view v,err) op (view t) ∧ stable v t.

  Theorem project_local c σ r t :
    local_run concrete projected c σ r t -> valid σ.1 ->
    local_run abstract calls c (view σ.1,σ.2) r (view t) ∧ stable σ.1 t.
  Proof.
    induction 1 as [c [v e] r t H|c [v e] q u err r t H _ IH|
      c [v e] f xs k u s mid r t H Hcall _ IH]; cbn [fst snd]; intros Hv;
      destruct (Hmove _ _ _ _ _ Hv H) as [Hact Hstable].
    - split; [by constructor|done].
    - destruct (IH (Hvalid _ _ Hv Hstable)) as [Hrest Ht].
      split; [by eapply LocalNext|by eapply Htrans].
    - have Hu := Hvalid _ _ Hv Hstable.
      destruct (Hcall Hu) as [Hrun Hmid].
      destruct (IH (Hvalid _ _ Hu Hmid)) as [Hrest Ht].
      rewrite Hrestore in Hrest. split.
      + eapply LocalRequest; [exact Hact|exact Hrun|exact Hrest].
      + eapply Htrans; first exact Hstable. by eapply Htrans.
  Qed.
End Projection.
