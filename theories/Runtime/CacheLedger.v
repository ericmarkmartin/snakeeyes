From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram OnError Modules
  ImportCache CacheStatus CacheConfirmation CacheProgram CacheProfile CachePlain
  CacheBalance CacheRunner Ledger.

Section Replies.
  Context {S A : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Variable item : A -> option Id.
  Definition issued_roots (out : api_result A Id) :=
    register (∅ : gmultiset Id) (issued item out).

  Lemma frame_register rs out : rs ⊎ issued_roots out = register rs (issued item out).
  Proof. unfold issued_roots. destruct (issued item out); simpl; multiset_solver. Qed.

  (* If one runner implements both views and its counted effect is
     balanced, this gives a compositional equivalence on any frame. *)
  Lemma track_runner (code : EffectProgram.program W A Id) plain counted :
    projects code plain -> implements counted code -> balance item counted ->
    tracks ∅ issued_roots plain counted.
  Proof.
    intros Hplain Hcount Hroots s rs out t ts. rewrite right_id frame_register.
    have Hrun : counted (s,rs) (code (s,rs)).1 (code (s,rs)).2 by apply Hcount.
    have Hledger := Hroots _ _ _ Hrun.
    rewrite Hcount (Hplain s rs).
    destruct (code (s,rs)) as [r [last roots]]. simpl in *. subst roots.
    by split; [intros [-> [= -> ->]]|intros [[-> ->] ->]].
  Qed.

  Lemma track_answer {B} (read : B -> S -> api_result A Id * S) a :
    tracks ∅ issued_roots (related (read a)) (observe item read (λ _,None) a).
  Proof.
    eapply (track_runner (reply item read (λ _,None) a)).
    - apply answered.
    - intros w. apply observe_at.
    - apply observe_balance.
  Qed.

  (* The caller retains the input occurrences only on success. *)
  Definition guarded (frame : gmultiset Id) (out : api_result A Id) :=
    match out with
    | Returned _ => frame ⊎ issued_roots out
    | Raised _ => ∅
    end.

  Lemma track_guarded {O} items release drop (x : O) plain counted :
    consumes items release drop -> tracks (S:=S) ∅ issued_roots plain counted ->
    tracks (items x) (guarded (items x))
      (on_error release x plain) (on_error drop x counted).
  Proof.
    intros Hd Hf. apply (track_guard _ _ _ _ _ _ _ _ Hd).
    pose proof (track_frame (items x) _ _ _ _ Hf) as Hheld. rewrite right_id in Hheld.
    apply (track_post _ _ _ _ _ Hheld). intros s [y|e] t Hrun; first done.
    simpl. multiset_solver.
  Qed.
End Replies.

Section Cache.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Variable chars : S -> Id -> option Text.text.
  Local Notation reg := (plain p chars).
  Local Notation counted := (profile p).
  Local Notation release := (release_value (module_ops reg)).
  Local Notation drop := (release_value (module_ops counted)).
  Local Notation issue := (issued_roots id).

  Lemma track_find key :
    tracks ∅ issue (find reg key) (find counted key).
  Proof.
    apply (track_runner _ (read p key)); [apply find_plain|apply read_ok|apply lookup_balance].
  Qed.

  Lemma track_again key old :
    tracks ∅ issue (read_again reg key old) (read_again counted key old).
  Proof.
    apply (track_runner _ (again p key old)); [apply repeat_plain|apply again_ok|apply reread_balance].
  Qed.

  Lemma consume_one :
    consumes (λ x,{[+ x +]}) release drop.
  Proof.
    intros x err s rs t ts. change ((t,ts) = released p x err (s,rs ⊎ {[+ x +]}) ↔
      t = dispose p x err s ∧ ts = rs).
    rewrite /released /=. split.
    - intros [= -> ->]. split; last multiset_solver. done.
    - intros [-> ->]. f_equal. multiset_solver.
  Qed.

  Lemma track_recheck old seen :
    tracks ({[+ old +]} ⊎ issue (Returned seen)) issue
      (recheck reg old seen) (recheck counted old seen).
  Proof.
    destruct seen as [x|]; unfold recheck.
    - change (same reg x old) with (same counted x old). destruct (same counted x old) as [->|Hne].
      + apply (track_cleanup _ _ _ _ _ _ _ _ consume_one), track_step. simpl. multiset_solver.
      + apply (track_chain _ (issued_roots (λ _ : unit,Some old))).
        * apply (track_cleanup _ _ _ _ _ _ _ _ consume_one), track_step. simpl. multiset_solver.
        * intros []. apply (track_cleanup _ _ _ _ _ _ _ _ consume_one), track_step. done.
        * done.
    - apply (track_cleanup _ _ _ _ _ _ _ _ consume_one), track_step. simpl. multiset_solver.
  Qed.
End Cache.
