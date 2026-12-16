From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text CacheProgram Ledger CacheLedger
  HookBody HookLedger HookProgram HookRunner ScopedCall HookNotice StatusPrefix.

(* Direct reports cover a suppressed warning, an escalation or any
   supplied policy callback. The Python branch exposes the nested
   hook lookup and display-function lookup as separate operations. *)
Inductive reporter (S Id : Type) :=
  | Direct (status : EffectProgram.program S unit Id)
  | Python (lookup : Id -> EffectProgram.program S Id Id)
           (display : Id -> EffectProgram.program S unit Id).
Arguments Direct {S Id} _.
Arguments Python {S Id} _ _.

Record callbacks (S Id : Type) := {
  imports : HookProgram.callbacks S Id;
  decode : text -> EffectProgram.program S Id Id;
  warnings : Id;
  report : reporter S Id
}.
Arguments imports {S Id} _.
Arguments decode {S Id} _.
Arguments warnings {S Id} _.
Arguments report {S Id} _.

Section Program.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation h := (imports c).
  Local Notation drop := (CacheProgram.dispose (cache_ops h)).
  Local Notation m := (HookProgram.public h).
  Local Notation q := (HookProgram.counted h).
  Local Notation key := (warnings c).
  Local Notation none := (λ _ : unit,@None Id).
  Local Notation read f := (λ a,related (f a)).
  Local Notation answer item f := (observe item f (λ _,None)).

  Definition announce route x :=
    match route with
    | Direct f => related f
    | Python get call => show m (read get) (read call) x
    end.
  Definition detailed route x :=
    match route with
    | Direct f => answer none (λ _ : Id,f) x
    | Python get call => show q (answer Some get) (answer none call) x
    end.

  Definition emit route x :=
    match route with
    | Direct f => f
    | Python get call => run_scoped (run_scoped (run_import h x) get drop) call drop
    end.

  Lemma track_report route x :
    tracks ∅ (issued_roots none) (announce route x) (detailed route x).
  Proof.
    destruct route as [f|get call].
    - exact (track_answer none (λ _ : Id,f) x).
    - apply track_show; [apply linked|intros; apply track_answer|intros; apply track_answer].
  Qed.

  Lemma report_ok route x :
    implements (announce route x) (emit route x).
  Proof.
    destruct route as [f|get call]; first apply related_ok.
    apply scoped_ok; [|intros; apply related_ok].
    apply scoped_ok; [apply import_ok|intros; apply related_ok].
  Qed.

  Definition ordinary :=
    before (announce (report c) key) (import_bytes m (read (decode c))).
  Definition precise :=
    before (detailed (report c) key) (import_bytes q (answer Some (decode c))).
  Definition run input := EffectProgram.bind (emit (report c) key)
    (λ _,run_bytes h (decode c) input).

  Lemma account raw :
    tracks ∅ (issued_roots Some) (ordinary raw) (precise raw).
  Proof.
    apply track_before; first apply track_report.
    exact (track_bytes m q (linked h) (read (decode c)) (answer Some (decode c))
      raw (track_answer Some (decode c) raw)).
  Qed.

  Lemma run_ok raw : implements (ordinary raw) (run raw).
  Proof. apply before_ok; [apply report_ok|apply bytes_ok]. Qed.

  Corollary skipped raw s e u :
    emit (report c) key s = (Raised e,u) -> run raw s = (Raised e,u).
  Proof. intros Hstep. by rewrite /run /EffectProgram.bind Hstep. Qed.

  Corollary resumed raw s u :
    emit (report c) key s = (Returned tt,u) -> run raw s = run_bytes h (decode c) raw u.
  Proof. intros Hstep. by rewrite /run /EffectProgram.bind Hstep. Qed.
End Program.
