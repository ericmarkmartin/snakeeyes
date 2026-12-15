From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Length LengthHint Indexed Collections SequenceIterator ArrayDrain ArrayTrace
  ArrayWorker ArrayProgram ArrayResize ArrayEvaluation HintExample ArrayDrainExample
  ArrayClient ArrayEnd.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import ArrayExecution.

(* A path on the finite input consumes exactly its installed prefix,
   including repetitions and aliases of the iterator. A successful
   exhaustion leaves no unconsumed input. *)
Section Order.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable f : failure.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Variable it : obj.
  Variable token : unit.
  Local Notation service := (allocator kind f dst deliver_to reply).
  Local Notation p := (worker (maximum:=maximum) kind service (read f)).
  Local Notation m := (ArrayProgram.model p).

  Lemma prepared_world stage c item w d after :
    prepare kind service stage c item w = (Returned d,after) ->
    input after = input w /\ retained after = retained w.
  Proof.
    rewrite /prepare. destruct (request kind stage c) as [amount|]; last by intros [= _ <-].
    change (ArrayResize.resize service stage c amount w) with (resize kind f stage c amount w).
    destruct (resize kind f stage c amount w) as [[y|e|e] ready] eqn:Hr; try discriminate.
    intros [= _ <-]. rewrite /resize in Hr.
    destruct f as [| |s|s]; try destruct (same_stage stage s); inversion Hr; done.
  Qed.

  Lemma remaining c w xs d last :
    path m it token c w xs d last ->
    input w = xs ++ input last /\ retained last = retained w.
  Proof.
    intros Hrun. induction Hrun as [|c w x mid d after xs last done Hr Hw Hpath IH];
      first done.
    apply (stored_result p) in Hw.
    change (append kind service c x mid = (Returned d,after)) in Hw.
    rewrite /append /bind in Hw.
    destruct (prepare kind service Grow c (Some x) mid) as [[ready|e] next] eqn:Hprep;
      last discriminate.
    have [Hin Hret] := prepared_world _ _ _ _ _ _ Hprep.
    injection Hw as _ <-. simpl in IH. rewrite Hin Hret in IH.
    apply (read_result p) in Hr.
    change (read f it token w = (Returned (Some x),mid)) in Hr.
    rewrite /read in Hr. destruct (input w) as [|v vs].
    - destruct f; discriminate.
    - injection Hr as <- <-. simpl in IH. by rewrite (proj1 IH) (proj2 IH).
  Qed.

  Lemma order n w c ready xs d last final y after :
    seed m n w (Returned c) ready ->
    path m it token c ready xs d last ->
    ArrayDrain.read m it token last (Returned None) final ->
    ArrayDrain.finish m d final (Returned y) after ->
    input w = xs /\ input after = [] /\ retained after = retained w.
  Proof.
    intros [_ ->] Hpath Hr Hfinish.
    have [Hin Hret] := remaining _ _ _ _ _ Hpath. simpl in Hin,Hret.
    apply (finished_result p) in Hfinish.
    change (ArrayResize.finish kind service d final = (Returned y,after)) in Hfinish.
    rewrite /ArrayResize.finish /bind in Hfinish.
    destruct (prepare kind service Trim d None final) as [[ready|e] next] eqn:Hprep;
      last discriminate.
    have [Hlast Hsaved] := prepared_world _ _ _ _ _ _ Hprep.
    injection Hfinish as _ <-. simpl. rewrite Hlast Hsaved.
    apply (read_result p) in Hr.
    change (read f it token last = (Returned None,final)) in Hr.
    rewrite /read in Hr. destruct (input last) eqn:He; last discriminate.
    rewrite app_nil_r in Hin. destruct f; try discriminate;
      injection Hr as <-; simpl; by rewrite He Hin Hret.
  Qed.
End Order.

Section Result.
  Variable f : failure.
  Variable n : length_value maximum.
  Variable x : obj.
  Local Notation m := (ArrayClient.protocol f n).

  Lemma ordered k w y after :
    collect_iterator m k x w (Returned y) after ->
    output after = Some (y,input w) /\ input after = [] /\ retained after = retained w.
  Proof.
    intros Hrun.
    destruct (contents_of get dynamic (hint n) defaults ArrayClient.allocate (lists f)
      (tuples f) payload (λ _, items) items k x w y after (ArrayClient.contents f n) Hrun)
      as (xs & Htrace & Hpayload).
    have Heq : input w = xs /\ input after = [] /\ retained after = retained w.
    { destruct k.
      - destruct Htrace as (mid & it & opened & amount & measured & c & ready & d & last &
          final & done & [_ ->] & [_ ->] & Hhint & Hseed & Hpath & Hr & Hfinish & Hd).
        apply close_clear in Hd. subst after.
        apply (estimate_at n ListPayload x w) in Hhint as [_ ->].
        exact (order ListPayload f y (λ _, y) (λ _, tt) it tt _ _ _ _ _ _ _ _ _ _ Hseed Hpath Hr Hfinish).
      - destruct Htrace as (it & opened & amount & measured & c & ready & d & last &
          final & done & [_ ->] & Hhint & Hseed & Hpath & Hr & Hfinish & Hd).
        apply close_clear in Hd. subst after.
        apply (estimate_at n TuplePayload x w) in Hhint as [_ ->].
        exact (order TuplePayload f Target target target it tt _ _ _ _ _ _ _ _ _ _ Hseed Hpath Hr Hfinish).
    }
    destruct Heq as [-> Hstate]. done.
  Qed.

  Lemma visible k w y after (base : collection_model world obj obj) :
    collect_iterator m k x w (Returned y) after ->
    Indexed.contents (arrays (observer base)) k after y = Some (input w).
  Proof.
    intros Hrun. have [Hout _] := ordered _ _ _ _ Hrun.
    have Hexact := exact_result base _ _ _ _ _ _ _ Hrun.
    change ((match observe k after y with Some _ => true | None => false end) = true) in Hexact.
    change (observe k after y = Some (input w)).
    rewrite /observe Hout in Hexact *.
    destruct (events after) as [|[] rest]; try discriminate.
    destruct k,(latest _) as [[]|]; try discriminate;
      destruct (decide (y = y)); [done|contradiction|done|contradiction].
  Qed.
End Result.
