From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Methods DirectMethod
  MethodChange MethodIndex IndexedInteger Floating Conversion FloatMethods NumberFloat
  FloatSceneGraph FloatGraph FloatDispatch.

Definition first m := emit (start m) (Invoke original source).
Definition installed m := emit (first m) Warning.
Definition reentered m := emit (installed m) (Invoke replacement source).
Definition warned m :=
  match m with
  | Promote => installed m
  | NestedFailure => reentered m
  | _ => emit (reentered m) (Release (box_id Seven) None)
  end.
Definition warning_result m : api_result unit nat :=
  match m with
  | Promote => Raised warning_error
  | NestedFailure => Raised nested_error
  | _ => Returned tt
  end.

Lemma nested_actual x tmp w out after :
  x = source ->
  reenter x tmp w out after <->
  chain install (λ _, chain (convert x) (discard_result release_value)) w out after.
Proof.
  intros ->. unfold reenter, nested. rewrite Nat.eqb_refl.
  have Hnested := nested_independent (emit w Warning) reenter eq_refl.
  split.
  - intros ([[]|e] & mid & [Hout Hmid] & H).
    + subst mid. exists (Returned tt),(emit w Warning). split; first done.
      destruct H as (r & ready & Hcall & Hd).
      exists r, ready. split; [exact (proj1 (Hnested r ready) Hcall)|done].
    + exists (Raised e), mid. split; first done. exact H.
  - intros ([[]|e] & mid & [Hout Hmid] & H).
    + subst mid. exists (Returned tt),(emit w Warning). split; first done.
      destruct H as (r & ready & Hcall & Hd).
      exists r, ready. split; [exact (proj2 (Hnested r ready) Hcall)|done].
    + exists (Raised e), mid. split; first done. exact H.
Qed.

Lemma warning_call m :
  effect_at (reenter source strict) (first m) (warning_result m) (warned m).
Proof.
  have Hi : effect_at install (first m) (warning_reply (first m)) (installed m).
  { done. }
  have Hr := after_install ordinary (installed m) eq_refl.
  rewrite /reenter. destruct m.
  all: try (apply chain_error_at; exact Hi).
  all: eapply chain_success_at; first exact Hi.
  all: rewrite /nested Nat.eqb_refl.
  all: try (apply chain_error_at; exact Hr).
  all: eapply chain_success_at; first exact Hr.
  all: done.
Qed.

Definition answer {A} (value : A) m : api_result A nat := match m with
  | Reenter => Returned value
  | Promote => Raised warning_error
  | BadReturn => Raised type_error
  | BadBody => Raised body_error
  | NestedFailure => Raised nested_error
  end.
Definition raw_answer := answer MinusOne.
Definition boxed_answer := answer (box_id MinusOne).
Definition raw_end m :=
  match m with
  | BadBody => first m
  | BadReturn => emit (first m) (Release invalid (Some type_error))
  | _ => emit (warned m) (Release strict (pending (raw_answer m)))
  end.
Definition boxed_end m :=
  match m with
  | Reenter => emit (raw_end m) (Box MinusOne)
  | _ => raw_end m
  end.

Lemma first_method m :
  effect_at (invoke_float (profile reenter) source) (start m)
    (reply original source (start m)) (first m).
Proof. apply invoked. exact (proj1 (proj2 (effective_method (start m)))). Qed.

Lemma rejected x w :
  effect_at (reject (A:=atom) (bad_input x)) w (Raised type_error) w.
Proof.
  intros out after. split; first by intros (e & -> & -> & ->).
  intros [-> ->]. by exists type_error.
Qed.

Theorem source_result m :
  effect_at (convert source) (start m) (boxed_answer m) (boxed_end m) /\
  effect_at (unbox source) (start m) (raw_answer m) (raw_end m).
Proof.
  destruct (source_dispatch reenter (start m)) as [Hr Hn].
  rewrite /unbox /convert /effect_at Hr Hn.
  have Hi := first_method m. have Hw := warning_call m.
  destruct m.
  - destruct (warned_at (profile reenter) source strict (start Reenter) (first Reenter)
      (warned Reenter) MinusOne (raw_end Reenter)
      Hi eq_refl eq_refl Hw eq_refl (λ _, iff_refl _)) as [Hd Hb].
    split; last exact Hd. intros out after. rewrite Hb.
    exact (boxes reenter MinusOne (raw_end Reenter) out after).
  - exact (warning_failed (profile reenter) source strict (start Promote) (first Promote)
      warning_error (warned Promote) (raw_end Promote)
      Hi eq_refl eq_refl Hw (λ _, iff_refl _)).
  - exact (invalid_at (profile reenter) source invalid (start BadReturn) (first BadReturn)
      type_error (first BadReturn) (raw_end BadReturn)
      Hi eq_refl eq_refl (rejected invalid _) (λ _, iff_refl _)).
  - destruct (invoked_error (profile reenter) source (start BadBody) body_error (first BadBody) Hi)
      as [Hraw Hboxed]. by split.
  - exact (warning_failed (profile reenter) source strict (start NestedFailure) (first NestedFailure)
      nested_error (warned NestedFailure) (raw_end NestedFailure)
      Hi eq_refl eq_refl Hw (λ _, iff_refl _)).
Qed.

Definition second_end := emit (boxed_end Reenter) (Invoke replacement source).
Theorem repeated_call :
  lookup_float (installed Reenter) source = Some replacement /\
  history (boxed_end Reenter) =
    [Invoke original source; Warning; Invoke replacement source;
     Release (box_id Seven) None; Release strict None; Box MinusOne] /\
  effect_at (convert source) (start Reenter) (Returned (box_id MinusOne)) (boxed_end Reenter) /\
  effect_at (convert source) (boxed_end Reenter) (Returned (box_id Seven)) second_end.
Proof.
  split; first exact (proj1 (proj2 (effective_method (installed Reenter)))).
  split; first done. split; first exact (proj1 (source_result Reenter)).
  exact (after_install reenter (boxed_end Reenter) eq_refl).
Qed.
