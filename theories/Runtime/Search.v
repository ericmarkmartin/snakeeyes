From Stdlib Require Import ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects.
Local Open Scope Z_scope.

Inductive search_op := Contains | Count | FirstIndex.
Inductive search_error := Absent | SearchOverflow.
Inductive decision := Continue (counter : Z) | Answer (n : Z) | Reject (why : search_error).

(* A count only increments on matches. An index may go out of range while
   scanning, but overflow is reported only when such an index is returned. *)
Definition decide_search (m : Z) op (n : Z) (observation : option bool) : decision :=
  match op, observation with
  | Contains, Some true => Answer 1
  | Contains, Some false => Continue 0
  | Contains, None => Answer 0
  | Count, Some true => if n <? m then Continue (n + 1) else Reject SearchOverflow
  | Count, Some false => Continue n
  | Count, None => Answer n
  | FirstIndex, Some true => if n <=? m then Answer n else Reject SearchOverflow
  | FirstIndex, Some false => Continue (n + 1)
  | FirstIndex, None => Reject Absent
  end.

Definition search_bound m op (n : Z) :=
  match op with Contains => n = 0 \/ n = 1 | _ => 0 <= n <= m end.

(* Bundle the runtime hooks so a client uses the same iterator and error
   behavior across all three operations. Acquisition includes replacement
   of a TypeError with the sequence-search diagnostic. A comparison also
   releases the item. Direct membership slots follow the documented
   0, 1 and -1 convention. *)
Record search_model (World Object Cursor Exception : Type) := {
  start_search : Object -> World -> api_result Cursor Exception -> World -> Prop;
  next_comparison : Cursor -> Object -> World -> api_result (option bool) Exception -> World -> Prop;
  search_failure : search_error -> World -> Exception -> World -> Prop;
  release_cursor : Cursor -> option Exception -> World -> World -> Prop;
  contains_slot : World -> Object -> bool;
  invoke_contains : Object -> Object -> World -> api_result bool Exception -> World -> Prop
}.

Arguments start_search {World Object Cursor Exception} _.
Arguments next_comparison {World Object Cursor Exception} _.
Arguments search_failure {World Object Cursor Exception} _.
Arguments release_cursor {World Object Cursor Exception} _.
Arguments contains_slot {World Object Cursor Exception} _.
Arguments invoke_contains {World Object Cursor Exception} _.

Section Search.
  Context {World Object Cursor Exception : Type}.
  Variable m : Z.
  (* Protocol hooks include the effects of acquiring the iterator, advancing
     and comparing by identity or equality, raising, and releasing the iterator. *)
  Variable model : search_model World Object Cursor Exception.

  Inductive scan (op : search_op) (it : Cursor) (needle : Object)
      : Z -> World -> api_result Z Exception -> World -> Prop :=
  | ScanMore n w observation mid k out after :
      next_comparison model it needle w (Returned observation) mid ->
      decide_search m op n observation = Continue k ->
      scan op it needle k mid out after -> scan op it needle n w out after
  | ScanDone n w observation mid r after :
      next_comparison model it needle w (Returned observation) mid ->
      decide_search m op n observation = Answer r ->
      release_cursor model it None mid after -> scan op it needle n w (Returned r) after
  | ScanReject n w observation mid why e pending after :
      next_comparison model it needle w (Returned observation) mid ->
      decide_search m op n observation = Reject why ->
      search_failure model why mid e pending -> release_cursor model it (Some e) pending after ->
      scan op it needle n w (Raised e) after
  | ScanError n w e pending after :
      next_comparison model it needle w (Raised e) pending -> release_cursor model it (Some e) pending after ->
      scan op it needle n w (Raised e) after.

  Definition use_contains op w seq :=
    match op with Contains => contains_slot model w seq | _ => false end.

  Inductive search_call (op : search_op) (seq needle : Object) (w : World)
      : api_result Z Exception -> World -> Prop :=
  | Membership b after : use_contains op w seq = true ->
      invoke_contains model seq needle w (Returned b) after ->
      search_call op seq needle w (Returned (if b then 1 else 0)) after
  | MembershipError e after : use_contains op w seq = true ->
      invoke_contains model seq needle w (Raised e) after -> search_call op seq needle w (Raised e) after
  | AcquireError e after : use_contains op w seq = false ->
      start_search model seq w (Raised e) after -> search_call op seq needle w (Raised e) after
  | Iterate it mid out after : use_contains op w seq = false ->
      start_search model seq w (Returned it) mid -> scan op it needle 0 mid out after ->
      search_call op seq needle w out after.

  Definition counter_valid op n := 0 <= n /\ (op = Count -> n <= m).

  Local Lemma scan_bound op it needle n w out after :
    scan op it needle n w out after -> counter_valid op n ->
    match out with Returned r => search_bound m op r | Raised _ => True end.
  Proof.
    intros H. induction H as
      [n w observation mid k out after Hobs Hstep Htail IH
      |n w observation mid r after Hobs Hstep Hfinish
      | | ]; intros Hvalid; try exact I.
    - apply IH. unfold counter_valid in *.
      destruct op, observation as [[|]|]; simpl in *; try discriminate;
        try (destruct (n <? m) eqn:Hlt; [apply Z.ltb_lt in Hlt | discriminate]);
        try (destruct (n <=? m); discriminate);
        inversion Hstep; subst; intuition congruence || lia.
    - unfold counter_valid in *.
      destruct op, observation as [[|]|]; simpl in *; try discriminate;
        try (destruct (n <? m); discriminate);
        try (destruct (n <=? m) eqn:Hle; [apply Z.leb_le in Hle | discriminate]);
        inversion Hstep; subst; intuition lia.
  Qed.

  Lemma search_result op seq needle w out after :
    0 <= m -> search_call op seq needle w out after ->
    match out with Returned r => search_bound m op r | Raised _ => True end.
  Proof.
    intros Hm Hcall. destruct Hcall; try exact I.
    - destruct op; simpl in *; try discriminate. destruct b; auto.
    - eapply scan_bound; [eassumption | unfold counter_valid; auto; lia].
  Qed.

  (* The membership check can consume part of a one-shot iterator. It
     may instead run a custom slot and mutate the receiver. Count sees
     the world left by that first operation. *)
  Definition count_if_present seq needle : effect World Z Exception :=
    chain (search_call Contains seq needle)
      (fun present => if present =? 1 then search_call Count seq needle else succeed 0).

  Lemma count_if_present_cases seq needle w out after :
    0 <= m ->
    count_if_present seq needle w out after <->
    (out = Returned 0 /\ search_call Contains seq needle w (Returned 0) after) \/
    (exists e, out = Raised e /\ search_call Contains seq needle w (Raised e) after) \/
    (exists mid, search_call Contains seq needle w (Returned 1) mid /\
                 search_call Count seq needle mid out after).
  Proof.
    intros Hm. split.
    - intros [[n|e] [mid [Hcall Hnext]]].
      + destruct (search_result _ _ _ _ _ _ Hm Hcall) as [-> | ->].
        * destruct Hnext as [-> ->]. left. auto.
        * right. right. eauto.
      + destruct Hnext as [-> ->]. right. left. eauto.
    - intros [[-> Hmiss]|[[e [-> Herror]]|[mid [Hhit Hcount]]]].
      + exists (Returned 0), after. split; auto. split; reflexivity.
      + exists (Raised e), after. auto.
      + exists (Returned 1), mid. auto.
  Qed.
End Search.

Arguments search_result {World Object Cursor Exception m model op seq needle w out after} _ _.
