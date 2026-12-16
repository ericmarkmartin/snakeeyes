From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram OnFailure PreserveError
  Ledger CacheProgram CacheLedger FailureLedger CountedRecovery StatusFilter FilterLedger
  ModuleRemoval HookFetch.

Record callbacks (S Id : Type) := {
  unlink : bool -> Id * Id -> EffectProgram.program S unit Id;
  is_missing : Id -> bool;
  dismiss : Id -> S -> S;
  chain_error : Id -> Id -> S -> Id * S
}.
Arguments unlink {S Id} _.
Arguments is_missing {S Id} _.
Arguments dismiss {S Id} _.
Arguments chain_error {S Id} _.

Section Removal.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Variable c : callbacks S Id.
  Local Notation W := (world S Id).
  Local Notation none := (λ _ : unit,@None Id).
  Local Notation test := (is_missing c).
  Local Notation merge := (chain_error c).

  Definition direct s := exact p s (mapping p s).
  Definition call b name s := unlink c b (mapping p s,name) s.

  Definition plain : profile S Id Id := {|
    ModuleRemoval.direct := direct;
    pop := λ name,related (call true name);
    erase := λ name,related (call false name);
    missing := test;
    clear := λ e s t,t = dismiss c e s;
    combine := report merge
  |}.

  Definition counted : profile W Id Id := {|
    ModuleRemoval.direct := λ w,direct w.1;
    pop := observe none (call true) (λ _,None);
    erase := observe none (call false) (λ _,None);
    missing := test;
    clear := λ e w t,t = (dismiss c e w.1,w.2);
    combine := λ old other,reported (counted_error (merge old other))
  |}.

  (* The pending indicator has its own root. [save] and [finish]
     explicitly move that occurrence across the inner deletion. *)
  Definition handler name := preserve save (delete counted name) (finish (report merge)).

  Lemma track_delete name :
    tracks ∅ (issued_roots none) (delete plain name) (delete counted name).
  Proof.
    pose proof (track_answer none (call true) name) as Hd.
    pose proof (track_silence _ _ test (clear plain) (clear counted)
      (track_answer none (call false) name)) as Hm.
    have Hclear : ∀ e s rs t more,
        clear counted e (s,rs) (t,more) ↔ clear plain e s t ∧ more = rs.
    { intros. cbn [clear plain counted]. by split; [intros [= -> ->]|intros [-> ->]]. }
    specialize (Hm Hclear). intros s rs out t more.
    unfold delete. cbn [ModuleRemoval.direct plain counted fst].
    destruct (direct s); [apply Hd|apply Hm].
  Qed.

  Theorem track_handler name : preserves (remove plain name) (handler name).
  Proof. apply track_recovery,track_delete. Qed.

  Definition run_delete name s :=
    if direct s then call true name s
    else run_filter test (dismiss c) (call false name) s.

  Definition recover name := run_recovery (run_delete name) merge.

  Lemma delete_ok name : implements (delete plain name) (run_delete name).
  Proof.
    intros s out t. unfold delete,run_delete. cbn [ModuleRemoval.direct plain].
    destruct (direct s); first exact (related_ok (call true name) s out t).
    exact (filter_ok test (dismiss c) _ _ (related_ok (call false name)) s out t).
  Qed.

  Lemma recover_ok name old s e t :
    remove plain name old s e t ↔ reported (recover name old) s e t.
  Proof. apply (recovery_ok _ _ _ _ (delete_ok name)); by intros. Qed.
End Removal.
