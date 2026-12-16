From Stdlib Require Import ZArith List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs BufferLayout
  BufferAccess.
Local Open Scope Z_scope.

Section Snapshot.
  Context {W O E T B A : Type}.
  Variable cm : codec_model W O E.
  Variable image : W -> issued T O B -> option text.
  Variable drop : O -> option E -> W -> W -> Prop.
  Variable use : O -> text -> effect W A E.
  Local Notation copy := (input_call cm (CopyBytes Bytes)).
  Local Notation view := (issued T O B).
  Implicit Types (i : view) (data : text).

  (* Sample under the active export, once. Later callbacks are allowed
     to rewrite the exporter without affecting the saved spelling. *)
  Definition sampled i w data :=
    image w i = Some data /\ character_count data = byte_count (layout (contents i)) /\
    Forall (fun c => 0 <= c < 256) data.

  Definition snapshot i : effect W (O * text) E :=
    fun w out after => exists data, sampled i w data /\
      match out with
      | Returned (tmp,s) => s = data /\ copy data w (Returned tmp) after
      | Raised e => copy data w (Raised e) after
      end.

  Definition saved (a : O * text) := cleanup drop (fst a) (use (fst a) (snd a)).

  Definition through_snapshot i := chain (snapshot i) saved.

  Lemma snapshot_data i w tmp data after :
    snapshot i w (Returned (tmp,data)) after ->
    sampled i w data /\ Codecs.buffer cm Bytes after tmp = Some data.
  Proof. by intros (s & Hs & -> & _ & Hb). Qed.

  Lemma snapshot_returned i w y after :
    through_snapshot i w (Returned y) after <->
    exists tmp data copied mid, sampled i w data /\
      copy data w (Returned tmp) copied /\
      use tmp data copied (Returned y) mid /\ drop tmp None mid after.
  Proof.
    unfold through_snapshot. rewrite chain_returned. split.
    - intros ([tmp data] & copied & (s & Hs & -> & Hcopy) & mid & Huse & Hd).
      by exists tmp,s,copied,mid.
    - intros (tmp & data & copied & mid & Hs & Hcopy & Huse & Hd).
      exists (tmp,data),copied. split; first by exists data. by exists mid.
  Qed.

  Lemma snapshot_raised i w e after :
    through_snapshot i w (Raised e) after <->
    (exists data, sampled i w data /\ copy data w (Raised e) after) \/
    exists tmp data copied mid, sampled i w data /\
      copy data w (Returned tmp) copied /\
      use tmp data copied (Raised e) mid /\ drop tmp (Some e) mid after.
  Proof.
    unfold through_snapshot. rewrite chain_raised. split.
    - intros [H|([tmp data] & copied & (s & Hs & -> & Hcopy) & mid & Huse & Hd)]; first by left.
      right. by exists tmp,s,copied,mid.
    - intros [H|(tmp & data & copied & mid & Hs & Hcopy & Huse & Hd)]; first by left.
      right. exists (tmp,data),copied. split; first by exists data. by exists mid.
  Qed.

  Lemma copy_failure i w e after :
    effect_at (snapshot i) w (Raised e) after ->
    effect_at (through_snapshot i) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma snapshot_at i w tmp data copied out mid after :
    effect_at (snapshot i) w (Returned (tmp,data)) copied ->
    effect_at (use tmp data) copied out mid ->
    (forall last, drop tmp (pending out) mid last <-> last = after) ->
    effect_at (through_snapshot i) w out after.
  Proof.
    intros Hcopy Huse Hd. eapply chain_success_at; first exact Hcopy.
    eapply cleanup_at; first exact Huse. done.
  Qed.

  (* A known sample fixes the spelling on both exits, even if the
     allocation service leaves a different source image. *)
  Lemma sampled_at i w data answer after :
    sampled i w data -> effect_at (copy data) w answer after ->
    effect_at (snapshot i) w
      (match answer with Returned tmp => Returned (tmp,data) | Raised e => Raised e end) after.
  Proof.
    intros Hsample Hcopy out last. split.
    - intros (other & Hother & H). have Heq : other = data.
      { destruct Hsample as [Hone _]. destruct Hother as [Htwo _]. congruence. }
      subst other. destruct out as [[tmp s]|e].
      + destruct H as [-> H]. by apply Hcopy in H as [<- ->].
      + by apply Hcopy in H as [<- ->].
    - intros [-> ->]. exists data. split; first done.
      destruct answer; first split; try done; by apply Hcopy.
  Qed.
End Snapshot.
