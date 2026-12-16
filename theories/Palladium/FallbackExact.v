From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop.
From SnakeEyes.Palladium Require Import FallbackControl.

Section Prefix.
  Context {W L Id E : Type}.
  Variable choose : W -> L -> list Id -> Id * option Id.
  Variable matches : E -> bool.
  Variable release : E -> W -> W -> Prop.
  Variable calls : positional W Id E.
  Variable key : L.
  Variable raw : list Id.
  Variable w : W.
  Variable f d : Id.
  Hypothesis Hchoice : choose w key raw = (f,Some d).
  Local Notation action := (fallback_action choose matches release calls key raw).

  (* An unknown primary may diverge or change the world on success.
     If every completed exception escapes, the whole call has the
     same outcomes as its primary even when a fallback is installed. *)
  Lemma skip_backup :
    (∀ e t, calls f raw w (Raised e) t -> matches e = false) ->
    ∀ r t, action w r t <-> calls f raw w r t.
  Proof.
    intros Hskip r t.
    have Hnone x u : calls f raw w x u ->
        retry_target matches (Some (d,raw)) x = None.
    { intros H. destruct x as [y|e]; first done.
      cbn [retry_target]. by rewrite (Hskip _ _ H). }
    unfold fallback_action. rewrite Hchoice. cbn [fst snd backup_slot]. split.
    - intros (reply & mid & Hcall & Hrest).
      rewrite /finish_pair (Hnone _ _ Hcall) in Hrest. by destruct Hrest as [-> ->].
    - intros Hcall. exists r,t. split; first done.
      by rewrite /finish_pair (Hnone _ _ Hcall).
  Qed.

  Lemma backup_at reply mid :
    effect_at (calls f raw) w reply mid ->
    ∀ r t, action w r t <-> finish_pair matches release calls (Some (d,raw)) reply mid r t.
  Proof.
    intros Hcall r t. unfold fallback_action. rewrite Hchoice. cbn [fst snd]. split.
    - intros (x & u & Hrun & Hrest). by apply Hcall in Hrun as [-> ->].
    - intros Hrest. exists reply,mid. split; [by apply Hcall|done].
  Qed.

  Theorem run_backup e mid u :
    effect_at (calls f raw) w (Raised e) mid ->
    matches e = true ->
    (∀ after, release e mid after <-> after = u) ->
    ∀ r t, action w r t <-> calls d raw u r t.
  Proof.
    intros Hcall Hcatch Hrelease r t. rewrite (backup_at _ _ Hcall) /finish_pair.
    cbn [retry_target]. rewrite Hcatch. split.
    - intros (z & Hz & Hrun). by apply Hrelease in Hz as ->.
    - intros Hrun. exists u. split; [by apply Hrelease|done].
  Qed.
End Prefix.
