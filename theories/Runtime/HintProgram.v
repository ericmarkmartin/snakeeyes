From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import base decidable numbers.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length LengthConversion
  ExceptionFilter.
From SnakeEyes.Runtime Require Import LengthHint EffectProgram.
Local Open Scope Z_scope.

Record hint_program (W O E : Type) (maximum : Z) := HintProgram {
  measure : O -> program W (option (length_value maximum)) E;
  lookup : O -> program W (option O) E;
  invoke : O -> program W O E;
  inspect : W -> O -> hint_view;
  is_type_error : E -> bool;
  clear : E -> W -> W;
  wrong : O -> W -> E * W;
  invalid : length_fault -> W -> E * W;
  drop : O -> option E -> W -> W
}.
Arguments HintProgram {W O E maximum} _ _ _ _ _ _ _ _ _.
Arguments measure {W O E maximum} _.
Arguments lookup {W O E maximum} _.
Arguments invoke {W O E maximum} _.
Arguments inspect {W O E maximum} _.
Arguments is_type_error {W O E maximum} _.
Arguments clear {W O E maximum} _.
Arguments wrong {W O E maximum} _.
Arguments invalid {W O E maximum} _.
Arguments drop {W O E maximum} _.

Section Run.
  Context {W O E : Type} {maximum : Z}.
  Variable p : hint_program W O E maximum.
  Variable default : length_value maximum.
  Local Notation len := (length_value maximum).
  Local Notation clean := (cleanup_with (drop p)).
  Local Notation release := (released (drop p)).
  Local Notation report := (invalid p).
  Local Notation test := (is_type_error p).
  Local Notation dismiss := (clear p).

  Definition model : hint_protocol W O E maximum :=
    HintProtocol (λ x, related (measure p x)) (λ x, related (lookup p x))
      (λ f, related (invoke p f)) (inspect p) test (λ e w last, last = clear p e w)
      (λ x, reported (wrong p x)) (λ fault, reported (report fault)) release.

  Definition number x z : program W len E :=
    match classify_length maximum z with
    | Returned n => clean x (ret n)
    | Raised NegativeLength => fail (λ w, report NegativeLength (drop p x None w))
    | Raised LengthOverflow => clean x (fail (report LengthOverflow))
    end.

  Lemma number_ok x z :
    implements (finish_length maximum release (invalid_length model) (x,z)) (number x z).
  Proof.
    rewrite /finish_length /number /=. destruct (classify_length maximum z) as [n|[]].
    - apply cleanup_ok, ret_ok.
    - intros w out last. split.
      + intros (first & -> & e & -> & -> & ->). done.
      + intros [-> ->]. exists (drop p x None w). split; first done.
        by exists (report NegativeLength (drop p x None w)).1.
    - apply cleanup_ok, fail_ok.
  Qed.

  Definition validate x : program W len E := λ w,
    match inspect p w x with
    | Declined => clean x (ret default) w
    | NotInteger => clean x (fail (wrong p x)) w
    | Integer n => if n <? -(maximum+1)
        then clean x (fail (report LengthOverflow)) w else number x n w
    end.

  Lemma validate_ok x : implements (convert model default x) (validate x).
  Proof.
    intros w out last. rewrite /convert /validate /LengthHint.inspect /=.
    destruct (inspect p w x) as [|z|].
    - exact (cleanup_ok (drop p) x _ _ (ret_ok default) w out last).
    - destruct (z <? -(maximum+1)); last exact (number_ok x z w out last).
      exact (cleanup_ok (drop p) x _ _ (fail_ok (report LengthOverflow)) w out last).
    - exact (cleanup_ok (drop p) x _ _ (fail_ok (wrong p x)) w out last).
  Qed.

  Definition try_method f := attempt test dismiss (clean f (invoke p f)).
  Definition answer value :=
    match value with Some x => validate x | None => ret default end.
  Definition call_bound f := bind (try_method f) answer.
  Definition resolve found :=
    match found with Some f => call_bound f | None => ret default end.
  Definition fallback x := bind (lookup p x) resolve.
  Definition use_length x found :=
    match found with Some n => ret n | None => fallback x end.
  Definition run x := bind (recover test dismiss (measure p x)) (use_length x).

  Lemma call_ok f : implements (call model f) (try_method f).
  Proof. apply attempt_ok, cleanup_ok, related_ok. Qed.

  Lemma bound_ok f : implements (LengthHint.invoke model default f) (call_bound f).
  Proof.
    apply bind_ok; first apply call_ok. intros [x|]; [apply validate_ok|apply ret_ok].
  Qed.

  Lemma search_ok x : implements (search model default x) (fallback x).
  Proof.
    apply bind_ok; first apply related_ok. intros [f|]; [apply bound_ok|apply ret_ok].
  Qed.

  Lemma run_ok x : implements (estimate model default x) (run x).
  Proof.
    apply bind_ok; first apply recover_ok, related_ok.
    intros [n|]; [apply ret_ok|apply search_ok].
  Qed.
End Run.
