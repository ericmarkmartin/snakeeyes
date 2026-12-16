From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* A result check may select a scalar or a structured payload. Exact
   results proceed directly. A strict subclass first emits a warning,
   which may execute arbitrary code or raise. *)
Record result_check (W O E V : Type) := CheckResult {
  view : W -> O -> option V;
  exact : W -> O -> bool;
  warn : O -> O -> effect W unit E;
  invalid : O -> O -> W -> E -> W -> Prop
}.
Arguments CheckResult {W O E V} _ _ _ _.
Arguments view {W O E V} _.
Arguments exact {W O E V} _.
Arguments warn {W O E V} _.
Arguments invalid {W O E V} _.

Section Checking.
  Context {W O E V : Type}.
  Variable p : result_check W O E V.
  Local Notation payload := (view p).
  Implicit Types (x tmp : O) (w mid ready after : W) (d : V).

  Definition present w x := match payload w x with Some _ => true | None => false end.
  Definition read tmp : effect W V E := fun w out after =>
    exists d, payload w tmp = Some d /\ out = Returned d /\ after = w.

  Definition exact_payload := forall w x, exact p w x = true -> present w x = true.
  Definition after_warning := forall x tmp w after,
    present w tmp = true -> warn p x tmp w (Returned tt) after ->
    present after tmp = true.

  (* The diagnostic sees both the original receiver and the actual
     slot result. On a successful subclass warning the payload is
     read in the world left by the warning machinery. *)
  Definition nonexact x tmp : effect W V E := fun w =>
    if present w tmp then chain (warn p x tmp) (fun _ => read tmp) w
    else reject (invalid p x tmp) w.

  Definition checked x tmp : effect W V E := fun w =>
    if exact p w tmp then read tmp w else nonexact x tmp w.

  Lemma read_at tmp w d :
    payload w tmp = Some d -> effect_at (read tmp) w (Returned d) w.
  Proof.
    intros Hd out after. split.
    - intros (d' & Hd' & -> & ->). by rewrite Hd in Hd'; injection Hd' as ->.
    - intros [-> ->]. by exists d.
  Qed.

  Variable drop : O -> option E -> W -> W -> Prop.
  Definition finish x tmp := cleanup drop tmp (checked x tmp).

  Lemma invalid_result x tmp mid out after :
    payload mid tmp = None ->
    cleanup drop tmp (nonexact x tmp) mid out after <->
      exists e ready, out = Raised e /\ invalid p x tmp mid e ready /\
        drop tmp (Some e) ready after.
  Proof.
    intros Hnone. rewrite /cleanup /nonexact /present Hnone. split.
    - intros (ready & (e & -> & H) & Hd). by exists e,ready.
    - intros (e & ready & -> & H & Hd). exists ready. split; last done. by exists e.
  Qed.

  Lemma strict_result x tmp mid d out after :
    payload mid tmp = Some d ->
    cleanup drop tmp (nonexact x tmp) mid out after <->
      (exists e ready, out = Raised e /\ warn p x tmp mid (Raised e) ready /\
        drop tmp (Some e) ready after) \/
      (exists v ready, out = Returned v /\ warn p x tmp mid (Returned tt) ready /\
        payload ready tmp = Some v /\ drop tmp None ready after).
  Proof.
    intros Hsome. rewrite /cleanup /nonexact /present Hsome. split.
    - intros (next & ([[]|e] & ready & Hwarn & H) & Hd).
      + destruct H as (v & Hp & -> & ->). right. by exists v,ready.
      + destruct H as [-> ->]. left. by exists e,ready.
    - intros [(e & ready & -> & Hwarn & Hd)|(v & ready & -> & Hwarn & Hp & Hd)].
      + exists ready. split; last done. by exists (Raised e),ready.
      + exists ready. split; last done. exists (Returned tt),ready.
        split; first done. by exists v.
  Qed.

  Lemma exact_at x tmp mid d after :
    exact p mid tmp = true -> payload mid tmp = Some d ->
    (forall last, drop tmp None mid last <-> last = after) ->
    effect_at (finish x tmp) mid (Returned d) after.
  Proof.
    intros He Hp Hdrop. eapply cleanup_at; last exact Hdrop.
    intros out last. rewrite /checked He. exact (read_at _ _ _ Hp out last).
  Qed.

  Lemma nonexact_at x tmp mid out after :
    exact p mid tmp = false ->
    finish x tmp mid out after <-> cleanup drop tmp (nonexact x tmp) mid out after.
  Proof. intros He. by rewrite /finish /cleanup /checked He. Qed.

  Lemma invalid_at x tmp mid e ready after :
    exact p mid tmp = false -> payload mid tmp = None ->
    effect_at (reject (A:=V) (invalid p x tmp)) mid (Raised e) ready ->
    (forall last, drop tmp (Some e) ready last <-> last = after) ->
    effect_at (finish x tmp) mid (Raised e) after.
  Proof.
    intros He Hnone Hr Hd. eapply cleanup_at; last exact Hd.
    intros out last. rewrite /checked He /nonexact /present Hnone. exact (Hr out last).
  Qed.

  Lemma warning_failed x tmp mid e ready after :
    exact p mid tmp = false -> present mid tmp = true ->
    effect_at (warn p x tmp) mid (Raised e) ready ->
    (forall last, drop tmp (Some e) ready last <-> last = after) ->
    effect_at (finish x tmp) mid (Raised e) after.
  Proof.
    intros He Hsub Hw Hd. eapply cleanup_at; last exact Hd.
    intros out last. rewrite /checked He /nonexact Hsub.
    exact (chain_error_at _ _ _ _ _ Hw out last).
  Qed.

  Lemma warned_at x tmp mid ready d after :
    exact p mid tmp = false -> present mid tmp = true ->
    effect_at (warn p x tmp) mid (Returned tt) ready ->
    payload ready tmp = Some d ->
    (forall last, drop tmp None ready last <-> last = after) ->
    effect_at (finish x tmp) mid (Returned d) after.
  Proof.
    intros He Hsub Hw Hp Hd. eapply cleanup_at; last exact Hd.
    intros out last. rewrite /checked He /nonexact Hsub (chain_at _ _ _ _ _ Hw).
    exact (read_at _ _ _ Hp out last).
  Qed.
End Checking.
