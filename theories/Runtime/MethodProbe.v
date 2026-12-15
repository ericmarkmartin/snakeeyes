From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods.

(* Separate a missing special method, a failed descriptor getter, and
   a failed call. Each caller supplies its own recovery policy. *)
Section Probe.
  Context `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Local Notation lookup := (find_special (method_attrs methods)).
  Local Notation prepare := (prepare_target methods).
  Local Notation target := (method_target Id).
  Local Notation drop := (drop_target methods).

  Definition invoke_empty (_ : Id) t := cleanup drop t (invoke_target methods [] t).
  Definition drop_then (action : Id -> effect W Id E) x t : effect W Id E :=
    λ w out after, exists mid, drop t None w mid /\ action x mid out after.

  Context {R : Type}.
  Variable key : list Z.
  Variable ready : Id -> target -> effect W R E.
  Variable failed : Id -> option E -> effect W R E.

  Definition resume_probe x (first : api_result target E) :=
    match first with
    | Returned t => ready x t
    | Raised e => failed x (Some e)
    end.

  Definition probe_method x : effect W R E := λ w,
    match lookup key w x with
    | None => failed x None w
    | Some d => λ out after, exists first mid,
        prepare d x w first mid /\ resume_probe x first mid out after
    end.

  Lemma probe_missing x w :
    lookup key w x = None -> probe_method x w = failed x None w.
  Proof. intros Hlookup. by rewrite /probe_method Hlookup. Qed.

  Lemma probe_at x w d first mid :
    lookup key w x = Some d -> effect_at (prepare d x) w first mid ->
    forall out after, probe_method x w out after <-> resume_probe x first mid out after.
  Proof.
    intros Hlookup Hprepare out after. rewrite /probe_method Hlookup. split.
    - intros (r & next & Hget & Hrest). by apply Hprepare in Hget as [-> ->].
    - intros Hrest. exists first, mid. split; last done. by apply Hprepare.
  Qed.

  Lemma probe_direct x w d t :
    lookup key w x = Some d -> direct_target methods d x w = Some t ->
    forall out after, probe_method x w out after <-> ready x t w out after.
  Proof.
    intros Hlookup Htarget. apply (probe_at _ _ d (Returned t)); first done.
    intros out after. by rewrite /prepare_target Htarget.
  Qed.
End Probe.
