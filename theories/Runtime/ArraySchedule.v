From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Length LengthHint Indexed Collections SequenceIterator ArrayDrain ArrayTrace
  ArrayWorker ArrayProgram ArrayResize ArrayEvaluation HintExample ArrayDrainExample
  ArrayClient ArrayEnd.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import ArrayExecution.

From SnakeEyes.Runtime Require Import ArrayCapacity ArrayOrder.

(* The allocation schedule only uses the estimate, the array kind and
   the number of yields. It does not inspect an input object. *)
Definition slots kind (n : length_value maximum) :=
  initial kind (Z.to_nat (length_Z n)).

Fixpoint capacity_after kind space count steps :=
  match steps with
  | 0 => space
  | S more => capacity_after kind (chosen space (before_store kind space count))
      (S count) more
  end.

Definition blocks f stage :=
  match f with
  | Refuse s | Retire s => same_stage stage s
  | _ => false
  end.

Definition forecast f n kind size : option obj :=
  let space := slots kind n in
  match f with
  | Available => None
  | EndError => Some Other
  | Refuse Grow | Retire Grow => if space <? size then Some Overflow else None
  | Refuse Trim | Retire Trim =>
      match before_finish kind (capacity_after kind space 0 size) size with
      | None => None
      | Some _ => Some Overflow
      end
  end.

(* Keep multiplicity and order when counting occurrences released
   before transfer. The event stream runs from newest to oldest. *)
Fixpoint drops (es : list event) : list (obj * obj) :=
  match es with
  | [] => []
  | Dropped x e :: tail => (x,e) :: drops tail
  | _ :: tail => drops tail
  end.

Section Execution.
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

  Lemma allowed stage c item w d after :
    prepare kind service stage c item w = (Returned d,after) ->
    (blocks f stage = true -> request kind stage c = None) /\
    output after = output w /\ drops (events after) = drops (events w).
  Proof.
    rewrite /prepare. destruct (request kind stage c) as [amount|]; last by intros [= _ <-].
    change (ArrayResize.resize service stage c amount w) with (resize kind f stage c amount w).
    rewrite /resize /blocks. destruct f as [| |s|s]; try destruct (same_stage stage s);
      try discriminate; intros [= _ <-]; repeat split; discriminate.
  Qed.

  Lemma store_step c x w d after :
    store m c x w (Returned d) after -> valid c ->
    items d = items c ++ [x] /\ valid d /\
    capacity d = chosen (capacity c) (before_store kind (capacity c) (used c)) /\
    (blocks f Grow = true -> capacity d = capacity c) /\
    output after = output w /\ drops (events after) = drops (events w).
  Proof.
    intros Hstore Hc.
    apply (stored_result p) in Hstore.
    change (append kind service c x w = (Returned d,after)) in Hstore.
    have [Hitems [Hcap Hvalid]] := append_ok _ _ _ _ _ _ _ Hstore.
    split; first done. split; first by apply Hvalid. split; first exact Hcap.
    rewrite /append /bind in Hstore.
    destruct (prepare kind service Grow c (Some x) w) as [[ready|e] mid] eqn:Hprep;
      last discriminate.
    have [Hallow [Hout Hd]] := allowed _ _ _ _ _ _ Hprep.
    split; first by intros H; rewrite Hcap (Hallow H).
    by injection Hstore as _ <-.
  Qed.

  Lemma installed c w xs d last :
    path m it token c w xs d last -> valid c ->
    items d = items c ++ xs /\ valid d /\
    capacity d = capacity_after kind (capacity c) (used c) (length xs) /\
    (blocks f Grow = true -> capacity d = capacity c) /\
    output last = output w /\ drops (events last) = drops (events w).
  Proof.
    intros Hpath. induction Hpath as [|c w x mid d after xs last done Hr Hw Hpath IH];
      intros Hvalid; first by rewrite app_nil_r.
    destruct (store_step _ _ _ _ _ Hw Hvalid)
      as (Hi & Hv & Hcap & Hsame & Hout & Hd).
    destruct (IH Hv) as (Hxs & Hv' & Hcap' & Hsame' & Hout' & Hd').
    split; first by rewrite Hxs Hi -app_assoc.
    split; first done. split.
    - have Hu : used d = S (used c) by rewrite /used Hi length_app /= Nat.add_1_r.
      by rewrite Hcap' Hcap Hu.
    - split; first by intros H; rewrite (Hsame' H) (Hsame H).
      rewrite Hout' Hout Hd' Hd. apply (read_result p) in Hr.
      change (read f it token w = (Returned (Some x),mid)) in Hr.
      rewrite /read in Hr. destruct (input w); first by destruct f; discriminate.
      by injection Hr as _ <-.
  Qed.

  Record loaded n (w : world) (xs : list obj) (c : cursor obj) (last : world) : Prop :=
    Loaded {
      prefix : input w = xs ++ input last;
      transferred : items c = xs;
      fits : valid c;
      space : capacity c = capacity_after kind (slots kind n) 0 (length xs);
      no_growth : blocks f Grow = true -> capacity c = slots kind n;
      output_eq : output last = output w;
      retained_eq : retained last = retained w;
      drops_eq : drops (events last) = drops (events w)
    }.

  Lemma advanced n w c ready xs d last :
    seed m n w (Returned c) ready -> path m it token c ready xs d last ->
    loaded n w xs d last.
  Proof.
    intros [Hc ->] Hpath. injection Hc as ->.
    destruct (installed _ _ _ _ _ Hpath ltac:(apply Nat.le_0_l))
      as (Hi & Hv & Hcap & Hsame & Hout & Hd).
    have [Hin Hret] := remaining kind f dst deliver_to reply it token _ _ _ _ _ Hpath.
    by constructor.
  Qed.

  Lemma finished n w y after :
    build m it token n w (Returned y) after ->
    forecast f n kind (length (input w)) = None.
  Proof.
    intros Hrun. apply chain_returned in Hrun as (c & ready & Hseed & Hloop).
    apply success in Hloop as (xs & d & last & mid & Hpath & Hread & Hfinish).
    have [Hin _] := order kind f dst deliver_to reply it token _ _ _ _ _ _ _ _ _ _
      Hseed Hpath Hread Hfinish.
    have [_ Hitems Hvalid Hcap Hsize _ _ _] := advanced _ _ _ _ _ _ _ Hseed Hpath.
    have Hu : used d = length xs by rewrite /used Hitems.
    apply (finished_result p) in Hfinish.
    change (ArrayResize.finish kind service d mid = (Returned y,after)) in Hfinish.
    rewrite /ArrayResize.finish /bind in Hfinish.
    destruct (prepare kind service Trim d None mid) as [[final|e] next] eqn:Hprep;
      last discriminate.
    have [Htrim _] := allowed _ _ _ _ _ _ Hprep.
    change (blocks f Trim = true -> before_finish kind (capacity d) (used d) = None)
      in Htrim. rewrite Hu in Htrim. rewrite /valid Hu in Hvalid.
    rewrite Hin /forecast -Hcap.
    apply (read_result p) in Hread.
    change (read f it token last = (Returned None,mid)) in Hread.
    destruct f as [| |[|]|[|]]; first done.
    - rewrite /read in Hread. by destruct (input last).
    - rewrite -(Hsize eq_refl) (proj2 (Nat.ltb_ge _ _) Hvalid). done.
    - by rewrite (Htrim eq_refl).
    - rewrite -(Hsize eq_refl) (proj2 (Nat.ltb_ge _ _) Hvalid). done.
    - by rewrite (Htrim eq_refl).
  Qed.
End Execution.
