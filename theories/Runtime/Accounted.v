From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram ReturnOrDrop CacheProgram.

(* The program sees only callback state. Its relation also records
   every outstanding occurrence. The caller may frame any multiset,
   including duplicates of the input or result. An exception occupies
   a separate indicator and issues no ordinary result occurrence. *)
Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation run A := (EffectProgram.program S A Id).

  Definition accounted_at {A} (take : option Id) (give : A -> option Id)
      (action : effect W A Id) (code : run A) (s : S) :=
    ∀ rs, effect_at action (s,register rs take) (code s).1
      ((code s).2,register rs (issued give (code s).1)).

  Definition accounted {A} take give (action : effect W A Id) (code : run A) :=
    ∀ s, accounted_at take give action code s.

  Lemma accounted_reply {A B} item (read : A -> S -> api_result B Id * S) a :
    accounted None item (observe item read (λ _,None) a) (read a).
  Proof. intros s rs. exact (observe_at item read (λ _,None) a (s,rs)). Qed.

  Lemma accounted_ret {A} (give : A -> option Id) a :
    accounted (give a) give (succeed a) (ret a).
  Proof. by intros s rs r last. Qed.

  (* The first result, when present, becomes the second operation's
     input. An error skips the second operation entirely. *)
  Lemma bind_at {A B} take middle give first next (f : run A) (k : A -> run B) s :
    accounted_at take middle first f s ->
    (∀ a, accounted (middle a) give (next a) (k a)) ->
    accounted_at take give (chain first next) (EffectProgram.bind f k) s.
  Proof.
    intros Hf Hk rs. specialize (Hf rs).
    unfold EffectProgram.bind. destruct (f s) as [[x|e] mid]; simpl in Hf.
    - exact (chain_success_at _ _ _ _ _ _ _ Hf (Hk x mid rs)).
    - exact (chain_error_at _ _ _ _ _ Hf).
  Qed.

  Lemma bind_ok {A B} take middle give first next (f : run A) (k : A -> run B) :
    accounted take middle first f ->
    (∀ a, accounted (middle a) give (next a) (k a)) ->
    accounted take give (chain first next) (EffectProgram.bind f k).
  Proof. intros Hf Hk s. exact (bind_at _ _ _ _ _ _ _ s (Hf s) Hk). Qed.

  Variable dispose : Id -> option Id -> S -> S.

  Definition remove x err (w : W) (after : W) :=
    after = (dispose x err w.1, w.2 ∖ {[+ x +]}).

  Lemma remove_middle (rs : gmultiset Id) obj item :
    register (rs ⊎ {[+ obj +]}) item ∖ {[+ obj +]} = register rs item.
  Proof. destruct item; simpl; multiset_solver. Qed.

  Lemma cleanup_ok {A} obj give action (f : run A) :
    accounted None give action f ->
    accounted (Some obj) give (cleanup remove obj action) (cleanup_with dispose obj f).
  Proof.
    intros Hf s rs. specialize (Hf s (rs ⊎ {[+ obj +]})).
    apply (cleanup_at _ _ _ _ _ _ _ Hf).
    by rewrite /remove /cleanup_with /= remove_middle.
  Qed.

  Definition return_checked obj (check : run unit) : run Id := λ s,
    match check s with
    | (Returned _,mid) => (Returned obj,mid)
    | (Raised e,mid) => (Raised e,dispose obj (Some e) mid)
    end.

  Lemma checked_ok obj action check :
    accounted None (λ _,None) action check ->
    accounted (Some obj) Some (return_or_drop remove obj action) (return_checked obj check).
  Proof.
    intros Hcheck s rs. specialize (Hcheck s (rs ⊎ {[+ obj +]})).
    unfold return_checked. destruct (check s) as [[[]|e] mid]; simpl in Hcheck;
      intros [x|err] last.
    - rewrite returned Hcheck /=. split; [by intros [-> [_ ->]]|by intros [[= ->] ->]].
    - rewrite rejected /=. split; last by intros [[=] _].
      intros (v & Hrun & _). by apply Hcheck in Hrun as [[=] _].
    - rewrite returned /=. split; last by intros [[=] _].
      intros [_ Hrun]. by apply Hcheck in Hrun as [[=] _].
    - rewrite rejected /=. split.
      + intros (v & Hrun & Hd). apply Hcheck in Hrun as [[= ->] ->].
        rewrite /remove /= in Hd.
        have Heq : (rs ⊎ {[+ obj +]}) ∖ {[+ obj +]} = rs by multiset_solver.
        by rewrite Heq in Hd.
      + intros [[= ->] ->]. exists (mid,rs ⊎ {[+ obj +]}).
        split; first by apply Hcheck. unfold remove. simpl. f_equal. multiset_solver.
  Qed.
End Accounting.
