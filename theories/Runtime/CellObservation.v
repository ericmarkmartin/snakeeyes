From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace IntegerWidths
  IndexedInteger OverflowCell LongObservation.
Local Open Scope Z_scope.

(* The acquisition history contains a Drop precisely on the rejected
   subclass path. On a successful acquisition the outer conversion
   releases the temporary after its own possible direction write. *)
Section History.
  Variable first last : Z -> Z.

  Definition advance (z : Z) ev :=
    match ev with
    | IndexCall => first z
    | Drop _ _ => last z
    | Warn | OverflowError => z
    end.

  Definition callbacks : cell_access history nat nat :=
    Access (λ _ w _ after initial final,
      exists events, after = w ++ events /\ final = fold_left advance events initial)
      (λ _ _ _ seen final, final = last seen).

  Definition final_value n (promote : bool) :=
    last (if promote then first 0 else prepared n (first 0)).
End History.

Definition result n (promote : bool) : api_result Z nat :=
  if promote then Raised warning_id else Returned n.
Definition final_history promote := LongObservation.observed (pending (result 0 promote)).

Section Outcomes.
  Variable first last : Z -> Z.
  Variable n : Z.
  Local Notation fixture promote :=
    (convert (profile n promote) (callbacks first last) source []).

  Lemma accepted out flag after :
    fixture false out flag after <->
    out = Returned n /\ flag = final_value first last n false /\ after = final_history false.
  Proof.
    rewrite /convert. change (Integral.integer_payload (base (profile n false)) [] source)
      with (@None Z). destruct out as [v|e].
    - split.
      + intros (tmp & mid & before & Hi & (events & Hevents & Hfirst) & Hd & Hlast).
        apply (validated_index n) in Hi as [[= -> ->] ->]. simpl in Hevents. subst events.
        change (before = first 0) in Hfirst. subst before. by split.
      + intros [[= ->] [-> ->]]. exists temporary, validated, (first 0).
        split; first by apply (validated_index n). split; last done. by exists validated.
    - split.
      + intros [Hi _]. by apply (validated_index n) in Hi as [Hbad _].
      + by intros [Hbad _].
  Qed.

  Lemma rejected out flag after :
    fixture true out flag after <->
    out = Raised warning_id /\ flag = final_value first last n true /\ after = final_history true.
  Proof.
    rewrite /convert. change (Integral.integer_payload (base (profile n true)) [] source)
      with (@None Z). destruct out as [v|e].
    - split.
      + intros (tmp & mid & before & Hi & _). by apply (rejected_index n) in Hi as [Hbad _].
      + by intros [Hbad _].
    - split.
      + intros [Hi (events & Hevents & Hflag)].
        apply (rejected_index n) in Hi as [[= ->] ->]. simpl in Hevents. subst events. done.
      + intros [[= ->] [-> ->]]. split; first by apply (rejected_index n).
        by exists (final_history true).
  Qed.

  Theorem output_exact promote out flag after :
    fixture promote out flag after <->
    out = result n promote /\ flag = final_value first last n promote /\ after = final_history promote.
  Proof. destruct promote; [apply rejected|apply accepted]. Qed.

  Lemma private_output_iff promote :
    safe_output (profile n promote) (callbacks first last) source [] <->
    final_value first last n promote = expected (result n promote).
  Proof.
    rewrite safe_iff. split.
    - intros H. apply (H (result n promote) _ (final_history promote)).
      by apply output_exact.
    - intros H out flag after Hstep.
      apply output_exact in Hstep as [-> [-> ->]]. done.
  Qed.
End Outcomes.

Lemma untouched n promote :
  safe_output (profile n promote) (callbacks id id) source [].
Proof.
  rewrite private_output_iff /final_value. destruct promote; first done.
  exact (prepared_zero n).
Qed.

Lemma rewritten_index n :
  safe_output (profile n false) (callbacks (λ _, 17) id) source [] <->
  ~in_field true 64 n.
Proof.
  rewrite private_output_iff /final_value /result /id /expected. split.
  - intros Heq Hfit. rewrite (prepared_fit n 17 Hfit) in Heq.
    destruct (direction_sign n) as [Hz|[Hz|Hz]]; congruence.
  - apply prepared_large.
Qed.

Lemma rewritten_last n promote :
  ~safe_output (profile n promote) (callbacks (λ _, 17) (λ _, 23)) source [].
Proof.
  rewrite private_output_iff /final_value /result /expected.
  destruct promote; first done. destruct (direction_sign n) as [-> | [-> | ->]]; done.
Qed.

(* A single integer makes the point of the release observable even
   after the callback has finished and the temporary is gone. *)
Definition index_write (_ : Z) := 17.
Definition release_write (seen : Z) := 20 + seen.

Definition probe n (promote : bool) :=
  if promote then 37 else
  if n <? - (long_max + 1) then 19 else if long_max <? n then 21 else 37.

Lemma probe_exact n promote :
  final_value index_write release_write n promote = probe n promote.
Proof.
  destruct promote; first done.
  rewrite /final_value /prepared /direction /Integral.report_overflow /probe.
  by destruct (n <? - (long_max + 1)), (long_max <? n).
Qed.

Lemma probe_cases :
  probe (-2^90) false = 19 /\ probe (2^90) false = 21 /\
  probe (-1) false = 37 /\ probe (2^90) true = 37.
Proof. vm_compute. done. Qed.
