From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Length LengthHint Indexed Collections SequenceIterator ArrayDrain ArrayTrace
  ArrayWorker ArrayProgram ArrayResize ArrayEvaluation HintExample ArrayDrainExample
  ArrayClient ArrayEnd.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import ArrayExecution.

From SnakeEyes.Runtime Require Import ArrayCapacity ArrayOrder ArrayAvailable ArraySchedule ArrayAbort.

(* For a failed growth, the first item outside the initial capacity
   was yielded and released. The rest of that suffix is unread. *)
Definition uninstalled f n kind (xs : list obj) :=
  if blocks f Grow then skipn (slots kind n) xs else [].

Definition withheld f n kind (xs : list obj) :=
  saved_prefix f (if blocks f Grow then firstn (slots kind n) xs else xs).

Record interruption f n kind w e after : Prop := Interruption {
  predicted : forecast f n kind (length (input w)) = Some e;
  unread : input after = tl (uninstalled f n kind (input w));
  prior : output after = old_output kind w;
  owned_slots : retained after = withheld f n kind (input w) ++ retained w;
  released_item : drops (events after) =
    dropped (hd_error (uninstalled f n kind (input w))) e ++ drops (events w)
}.

Section Summary.
  Variable kind : array_kind.
  Variable f : failure.
  Variable n : length_value maximum.
  Variable w : world.

  Lemma at_end xs c last e after :
    loaded kind f n w xs c last ->
    input last = [] ->
    cleanup_facts kind f c last None e after ->
    blocks f Grow = false ->
    forecast f n kind (length xs) = Some e ->
    interruption f n kind w e after.
  Proof.
    intros [Hin Hitems _ _ _ Hout Hret Hdrop] He
      [Hin' Hout' Hret' Hdrop'] Hblock Hforecast.
    rewrite He app_nil_r in Hin. constructor.
    - by rewrite Hin.
    - by rewrite Hin' He /uninstalled Hblock.
    - by rewrite Hout' /old_output Hout.
    - by rewrite Hret' Hitems Hret /withheld Hblock Hin.
    - by rewrite Hdrop' /uninstalled Hblock Hdrop.
  Qed.

  Lemma at_growth xs c last x mid e after :
    loaded kind f n w xs c last ->
    blocks f Grow = true -> e = Overflow ->
    (exists amount, before_store kind (capacity c) (used c) = Some amount) ->
    input last = x :: input mid -> output mid = output last ->
    retained mid = retained last -> drops (events mid) = drops (events last) ->
    cleanup_facts kind f c mid (Some x) e after ->
    interruption f n kind w e after.
  Proof.
    intros [Hin Hitems Hvalid _ Hfixed Hout Hret Hdrop] Hblock -> [amount Hreq]
      Hnext Hout' Hret' Hdrop' [Hlast Hout'' Hret'' Hdrop''].
    have Hfull : length xs = slots kind n.
    { rewrite /before_store in Hreq. destruct (used c <? capacity c) eqn:Hlt;
        first discriminate.
      apply Nat.ltb_ge in Hlt. rewrite /valid /used Hitems (Hfixed Hblock) in Hvalid.
      rewrite /used Hitems (Hfixed Hblock) in Hlt. lia. }
    rewrite Hnext in Hin.
    have Hextra : (slots kind n <? length (input w)) = true.
    { apply Nat.ltb_lt. rewrite Hin length_app /=. lia. }
    have Hrest : uninstalled f n kind (input w) = x :: input mid.
    { by rewrite /uninstalled Hblock Hin -Hfull skipn_app skipn_all Nat.sub_diag. }
    constructor.
    - destruct f as [| |[|]|[|]]; try discriminate; by rewrite /forecast Hextra.
    - by rewrite Hlast Hrest.
    - by rewrite Hout'' /old_output Hout' Hout.
    - by rewrite Hret'' Hret' Hret Hitems /withheld Hblock Hin -Hfull firstn_app
        firstn_all Nat.sub_diag /= app_nil_r.
    - by rewrite Hdrop'' Hdrop' Hdrop Hrest.
  Qed.
End Summary.

Section Computation.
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

  Lemma failed n w e after :
    build m it token n w (Raised e) after ->
    interruption f n kind w e (cleanup_failed kind e after).
  Proof.
    intros Hrun. apply chain_raised in Hrun as [[H _]|(c & ready & Hseed & Hloop)];
      first discriminate.
    apply ArrayTrace.failure in Hloop as (xs & d & last & Hpath & Hfailure).
    have Hloaded := advanced kind f dst deliver_to reply it token _ _ _ _ _ _ _ Hseed Hpath.
    destruct Hfailure as [(mid & Hr & Hd)|[(x & mid & Hr & Hs)|(mid & Hr & Hfinish)]].
    - have [Hend [He [Hempty Hfacts]]] :=
        read_abort kind f dst deliver_to reply it token _ _ _ _ _ Hr Hd.
      eapply at_end; [exact Hloaded|exact Hempty|exact Hfacts|by rewrite Hend|by rewrite Hend He].
    - destruct (growth_abort kind f dst deliver_to reply it token _ _ _ _ _ _ Hr Hs)
        as (Hb & He & Hreq & Hin & Hout & Hret & Hd & Hfacts).
      exact (at_growth kind f n w xs d last x mid e _ Hloaded Hb He Hreq Hin Hout Hret Hd Hfacts).
    - destruct (trim_abort kind f dst deliver_to reply it token _ _ _ _ _ Hr Hfinish)
        as (Hb & He & [amount Hreq] & Hempty & Hfacts).
      eapply at_end; [exact Hloaded|exact Hempty|exact Hfacts| |].
      + by destruct f as [| |[|]|[|]].
      + destruct Hloaded as [_ Hitems _ Hcap _ _ _ _].
        rewrite /used Hitems Hcap in Hreq.
        destruct f as [| |[|]|[|]]; try discriminate; by rewrite /forecast He Hreq.
  Qed.
End Computation.


Definition verdict f n kind w (out : api_result obj obj) after :=
  match out with
  | Returned _ => forecast f n kind (length (input w)) = None
  | Raised e => interruption f n kind w e after
  end.

Lemma evaluated f n kind w :
  let answer := evaluate f n kind w in verdict f n kind w answer.1 answer.2.
Proof.
  destruct kind.
  - have Hbuild : build (lists f Target) Iterator tt n w (list_run f n w).1 (list_run f n w).2.
    { by apply (run_ok (list_program f Target) Iterator tt rank
        (progress ListPayload f Target (λ _, Target) (λ _, tt) Iterator tt) n w). }
    rewrite /evaluate /build_list.
    destruct (list_run f n w) as [[[]|e] last].
    + exact (finished ListPayload f Target (λ _, Target) (λ _, tt)
        Iterator tt n w tt last Hbuild).
    + exact (failed ListPayload f Target (λ _, Target) (λ _, tt)
        Iterator tt n w e last Hbuild).
  - have Hbuild : build (tuples f) Iterator tt n w (tuple_run f n w).1 (tuple_run f n w).2.
    { by apply (run_ok (tuple_program f) Iterator tt rank
        (progress TuplePayload f Target target target Iterator tt) n w). }
    rewrite /evaluate. destruct (tuple_run f n w) as [[y|e] last].
    + exact (finished TuplePayload f Target target target Iterator tt n w y last Hbuild).
    + exact (failed TuplePayload f Target target target Iterator tt n w e last Hbuild).
Qed.

Theorem exact_forecast f n kind w :
  forecast f n kind (length (input w)) = pending (evaluate f n kind w).1.
Proof.
  have H := evaluated f n kind w. destruct (evaluate f n kind w) as [[y|e] last].
  - exact H.
  - exact (predicted _ _ _ _ _ _ H).
Qed.

Theorem no_failure f n kind w (base : collection_model world obj obj) :
  forecast f n kind (length (input w)) = None ->
  exists y after,
    evaluate f n kind w = (Returned y,after) /\
    Indexed.contents (arrays (observer base)) kind after y = Some (input w) /\
    input after = [] /\ kept after = input w ++ retained w.
Proof.
  rewrite exact_forecast. intros H. apply output_when.
  destruct (evaluate f n kind w) as [[y|e] last]; first by exists y.
  discriminate.
Qed.

Theorem predicted_failure f n kind w e :
  forecast f n kind (length (input w)) = Some e ->
  exists after, evaluate f n kind w = (Raised e,after) /\
    interruption f n kind w e after.
Proof.
  rewrite exact_forecast. have H := evaluated f n kind w.
  destruct (evaluate f n kind w) as [[y|err] last]; first discriminate.
  intros [= <-]. by exists last.
Qed.

Record cancelled f n kind xs e after : Prop := Cancelled {
  no_output : output after = None;
  outstanding : kept after = withheld f n kind xs;
  suffix : input after = tl (uninstalled f n kind xs);
  one_drop : drops (events after) = dropped (hd_error (uninstalled f n kind xs)) e
}.

Lemma initial_failure f n kind xs e :
  forecast f n kind (length xs) = Some e ->
  exists after, evaluate f n kind (start xs) = (Raised e,after) /\
    cancelled f n kind xs e after.
Proof.
  intros H. destruct (predicted_failure f n kind (start xs) e H)
    as (after & Hrun & [Hpred Hin Hout Hret Hd]).
  have Hnone : output after = None by rewrite Hout; destruct kind.
  exists after. split; first done. constructor; try done.
  - by rewrite /kept Hnone Hret /= app_nil_r.
  - by rewrite Hd /= app_nil_r.
Qed.

Lemma hidden f n kind xs e after view dst :
  cancelled f n kind xs e after -> observe view after dst = None.
Proof. intros [H _ _ _]. by rewrite /observe H. Qed.

Lemma growth_fault f n kind (xs : list obj) x rest :
  blocks f Grow = true -> length xs = slots kind n ->
  forecast f n kind (length (xs ++ x :: rest)) = Some Overflow.
Proof.
  intros Hblock Hsize.
  have Hlen : (slots kind n <? length (xs ++ x :: rest)) = true.
  { apply Nat.ltb_lt. rewrite length_app /=. lia. }
  destruct f as [| |[|]|[|]]; try discriminate; by rewrite /forecast Hlen.
Qed.

Lemma growth_outcome f n kind xs x rest after :
  blocks f Grow = true -> length xs = slots kind n ->
  cancelled f n kind (xs ++ x :: rest) Overflow after ->
  output after = None /\ kept after = saved_prefix f xs /\
  input after = rest /\ drops (events after) = [(x,Overflow)].
Proof.
  intros Hblock Hsize [Hout Hkept Hinput Hd].
  have Hrest : uninstalled f n kind (xs ++ x :: rest) = x :: rest.
  { by rewrite /uninstalled Hblock -Hsize skipn_app skipn_all Nat.sub_diag. }
  rewrite Hinput Hd Hrest Hout Hkept /withheld Hblock -Hsize firstn_app
    firstn_all Nat.sub_diag /= app_nil_r. done.
Qed.

Lemma trim_fault f n kind size amount :
  blocks f Trim = true ->
  before_finish kind (capacity_after kind (slots kind n) 0 size) size = Some amount ->
  forecast f n kind size = Some Overflow.
Proof.
  intros Hblock Hrequest.
  destruct f as [| |[|]|[|]]; try discriminate; by rewrite /forecast Hrequest.
Qed.

Lemma exhausted_outcome f n kind xs e after :
  blocks f Grow = false ->
  cancelled f n kind xs e after ->
  output after = None /\ kept after = saved_prefix f xs /\
  input after = [] /\ drops (events after) = [].
Proof.
  intros Hblock [Hout Hkept Hinput Hd].
  by rewrite Hinput Hd Hout Hkept /uninstalled /withheld Hblock.
Qed.


(* List allocation rounds an odd estimate up. The very same growth
   failure can therefore remain unreachable for the list worker. *)
Example rounded_capacity :
  forecast (Refuse Grow) one ListPayload 2 = None /\
  forecast (Refuse Grow) one TuplePayload 2 = Some Overflow /\
  forecast (Retire Trim) one ListPayload 2 = None /\
  forecast (Retire Trim) one TuplePayload 2 = Some Overflow.
Proof. vm_compute. repeat split; reflexivity. Qed.

Example aliased_release :
  let xs := [Item;Item;Item;Source] in
  let after := (evaluate (Retire Grow) one ListPayload (start xs)).2 in
  (evaluate (Retire Grow) one ListPayload (start xs)).1 = Raised Overflow /\
  output after = None /\ input after = [Source] /\
  kept after = [Item;Item] /\ drops (events after) = [(Item,Overflow)].
Proof. vm_compute. repeat split; reflexivity. Qed.
