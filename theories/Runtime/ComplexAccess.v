From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult
  Methods CheckedMethod Floating ResultCheck ComplexMethods.

Section Projection.
  Context `{Countable Id} {W Slot E D : Type}.
  Variable p : complex_methods W Id Slot E D.
  Local Notation fp := (numbers p).
  Local Notation m := (methods p).
  Local Notation payload := (complex_payload fp).
  Local Notation api := (installed p).

  Lemma via_method imag x w d out after :
    lookup p w x = Some d ->
    convert_component api imag x w out after <->
    map_effect (component imag) (method_parts p d x) w out after.
  Proof.
    intros Hf. have Hprobe : try_complex api x w = map_effect Some (method_parts p d x) w.
    { cbn [installed try_complex]. by rewrite /probe Hf. }
    split.
    - intros Hconvert. destruct Hconvert as [z last Hv | e last He | mid v last Hnone Hraw |
        mid e last Hnone Hraw].
      + rewrite Hprobe mapped_success in Hv. destruct Hv as (pair & Hpair & [= ->]).
        apply mapped_success. by exists pair.
      + rewrite Hprobe mapped_failure in He. by apply mapped_failure.
      + rewrite Hprobe mapped_success in Hnone. by destruct Hnone as (pair & _ & Hbad).
      + rewrite Hprobe mapped_success in Hnone. by destruct Hnone as (pair & _ & Hbad).
    - rewrite mapped. intros ([z|e] & Hout & ->).
      + apply Special. rewrite Hprobe mapped_success. by exists z.
      + apply SpecialError. by rewrite Hprobe mapped_failure.
  Qed.

  Lemma via_fallback imag x w out after :
    lookup p w x = None ->
    convert_component api imag x w out after <->
    map_effect (component imag) (fallback p x) w out after.
  Proof.
    intros Hnone. have Hprobe : try_complex api x w = succeed None w.
    { cbn [installed try_complex]. by rewrite /probe Hnone. }
    split.
    - intros Hconvert. destruct Hconvert as [z last Hv | e last He | mid v last Hmiss Hraw |
        mid e last Hmiss Hraw].
      + rewrite Hprobe in Hv. by destruct Hv as [Hbad _].
      + rewrite Hprobe in He. by destruct He as [Hbad _].
      + rewrite Hprobe in Hmiss. destruct Hmiss as [_ ->]. rewrite mapped_success.
        exists (real_pair p v). split; last by destruct imag.
        apply mapped_success. by exists v.
      + rewrite Hprobe in Hmiss. destruct Hmiss as [_ ->].
        by rewrite mapped_failure /fallback mapped_failure.
    - rewrite mapped. intros ([z|e] & Hout & ->).
      + apply mapped_success in Hout as (v & Hraw & ->).
        replace (component imag (real_pair p v)) with (if imag then positive_zero api else v);
          last by destruct imag.
        eapply Fallback; [rewrite Hprobe; done|exact Hraw].
      + apply mapped_failure in Hout. eapply FallbackError; [rewrite Hprobe; done|exact Hout].
  Qed.

  Lemma converted imag x w out after :
    payload w x = None ->
    convert_component api imag x w out after <-> access p imag x w out after.
  Proof.
    intros Hnone. destruct (lookup p w x) as [d|] eqn:Hf.
    - rewrite (via_method _ _ _ _ _ _ Hf) /access !mapped.
      by rewrite (found p d x w Hnone Hf).
    - rewrite (via_fallback _ _ _ _ _ Hf) /access !mapped.
      by rewrite (missing p x w Hnone Hf).
  Qed.

  (* Installing the detailed probe is compatible in both directions
     with the original public relation, including fallback failures. *)
  Theorem access_equiv imag x w out after :
    access p imag x w out after <-> extract api (part imag) x w out after.
  Proof.
    destruct (payload w x) as [z|] eqn:Hp.
    - rewrite (direct p imag x w z Hp out after).
      by destruct imag; cbn [part extract installed complex_payload]; rewrite Hp.
    - rewrite -(converted imag x w out after Hp).
      by destruct imag; cbn [part extract installed complex_payload]; rewrite Hp.
  Qed.
End Projection.
