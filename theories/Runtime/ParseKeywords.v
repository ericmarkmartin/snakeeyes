From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Text Indexed ParseArgs.

(* Names are decoded Python strings. Only the initial block of
   positional-only parameters has empty names. *)
Definition parameter_name (s : text) :=
  s <> [] /\ valid_text s /\ Forall (fun c => c <> 0%Z /\ surrogate c = false) s.

Definition signature p names :=
  length names = arity p /\
  exists pos named, names = repeat [] pos ++ named /\ pos <= positional p /\
    NoDup named /\ Forall parameter_name named.

(* A None key is a non-string with inert comparisons against strings.
   The caller establishes a stable dictionary view. Lookups can still
   fail when constructing a key from a C string. *)
Definition keywords O := list (option text * O).
Record keyword_model (W O E : Type) := KeywordModel {
  parser_ops : parser W O E;
  dictionary : W -> O -> option (keywords O);
  stable_lookup : W -> O -> Prop;
  lookup_can_fail : W -> nat -> Prop
}.
Arguments KeywordModel {W O E} _ _ _ _.
Arguments parser_ops {W O E} _.
Arguments dictionary {W O E} _.
Arguments stable_lookup {W O E} _.
Arguments lookup_can_fail {W O E} _.

Section Scan.
  Context {O : Type}.
  Implicit Types (kw : keywords O) (args : list O) (names used : list text).
  Implicit Types (fault : option nat).

  (* Drop the one entry already consumed, preserving insertion order
     for the final check for invalid keys. Parameter names are unique. *)
  Fixpoint take_named (key : text) kw : option O * keywords O :=
    match kw with
    | [] => (None, [])
    | (k,v) :: rest =>
        match base.decide (k = Some key) with
        | left _ => (Some v, rest)
        | right _ => let '(x,tail) := take_named key rest in (x, (k,v) :: tail)
        end
    end.

  Definition look key kw fault : option (option O * keywords O * option nat) :=
    match key, kw, fault with
    | [], _, _ | _, [], _ => Some (None, kw, fault)
    | _, _, Some 0 => None
    | _, _, _ => Some (take_named key kw, Nat.pred <$> fault)
    end.

  Fixpoint leftover used kw fault : report O problem :=
    match kw with
    | [] => accepted []
    | (k,_) :: _ =>
      match used with
      | [] => rejected (if k is Some _ then UnknownKeyword else NonStringKey)
      | key :: rest =>
        match look key kw fault with
        | None => rejected LookupFailure
        | Some (Some _, _, _) => rejected DuplicateArgument
        | Some (None, _, next) => leftover rest kw next
        end
      end
    end.

  Definition prefix (value : option O) (r : report O problem) :=
    Report (value :: writes r) (status r).

  (* The check for too many positional arguments occurs at '$'.
     A missing required positional-only argument delays the exception
     in CPython, but no more outputs are written along that path. *)
  Fixpoint scan names need room args kw used fault : report O problem :=
    match names with
    | [] => leftover used kw fault
    | key :: rest =>
      match args with
      | x :: tail =>
        match room with
        | 0 => rejected WrongCount
        | S n => prefix (Some x) (scan rest (Nat.pred need) n tail kw (used ++ [key]) fault)
        end
      | [] =>
        match look key kw fault with
        | None => rejected LookupFailure
        | Some (Some y, remaining, next) =>
            prefix (Some y) (scan rest (Nat.pred need) (Nat.pred room) [] remaining used next)
        | Some (None, _, next) =>
            match need, kw with
            | S _, _ => rejected (if key is [] then WrongCount else MissingArgument)
            | 0, [] => accepted []
            | 0, _ => prefix None (scan rest 0 (Nat.pred room) [] kw used next)
            end
        end
      end
    end.

  Definition arrange p names args kw fault : report O problem :=
    if (length args + length kw <=? length names)%nat
    then scan names (required p) (positional p) args kw [] fault
    else rejected WrongCount.

  Lemma leftover_empty used kw fault : writes (leftover used kw fault) = [].
  Proof.
    revert fault. induction used as [|k rest IH]; intros fault; destruct kw as [|[key v] tail];
      try done.
    cbn [leftover]. destruct (look k _ _) as [[[[] rem] next]|]; [done|apply IH|done].
  Qed.

  Lemma scan_bound names need room args kw used fault :
    length (writes (scan names need room args kw used fault)) <= length names.
  Proof.
    revert need room args kw used fault. induction names as [|key rest IH];
      intros need room args kw used fault; cbn [scan].
    - by rewrite leftover_empty.
    - destruct args as [|x xs].
      + destruct (look key kw fault) as [[[[y|] rem] next]|]; last by simpl; lia.
        * simpl. apply le_n_S, IH.
        * destruct need, kw; simpl; first [apply le_n_S, IH | lia].
      + destruct room; simpl; first lia. apply le_n_S, IH.
  Qed.

  Lemma positional_success names need room args used fault :
    need <= length args -> length args <= room -> length args <= length names ->
    scan names need room args [] used fault = accepted args.
  Proof.
    revert need room args used. induction names as [|key rest IH];
      intros need room [|x xs] used Hneed Hroom Hlen; simpl in *; try lia.
    - by destruct used.
    - destruct need; last lia. by destruct key.
    - destruct room; first lia. rewrite IH; try lia. done.
  Qed.

  Lemma no_keywords p names args fault :
    length names = arity p -> required p <= length args <= positional p ->
    arrange p names args [] fault = accepted args.
  Proof.
    intros Hnames Hbounds. rewrite /arrange Nat.add_0_r.
    have Hlen : length args <= length names by rewrite Hnames /arity; lia.
    rewrite (proj2 (Nat.leb_le _ _) Hlen). apply positional_success; lia.
  Qed.

  Local Notation xkey := ([120%Z] : text).
  Local Notation ykey := ([121%Z] : text).
  Local Notation zkey := ([122%Z] : text).

  Lemma skipped_middle x z :
    arrange (Pattern 1 2 0) [xkey;ykey;zkey] [x] [(Some zkey,z)] None =
    Report [Some x;None;Some z] (Returned tt).
  Proof. done. Qed.

  Lemma at_keyword_boundary x y :
    arrange (Pattern 1 0 1) [xkey;ykey] [x;y] [] None =
    Report [Some x] (Raised WrongCount).
  Proof. done. Qed.

  Lemma missing_before_duplicate x y :
    arrange (Pattern 2 0 0) [xkey;ykey] [x] [(Some xkey,y)] None =
    Report [Some x] (Raised MissingArgument).
  Proof. done. Qed.

  Lemma duplicate_after_write x y :
    arrange (Pattern 1 1 0) [xkey;ykey] [x] [(Some xkey,y)] None =
    Report [Some x;None] (Raised DuplicateArgument).
  Proof. done. Qed.

  Lemma lookup_after_skip x z :
    arrange (Pattern 1 2 0) [xkey;ykey;zkey] [x] [(Some zkey,z)] (Some 1) =
    Report [Some x;None] (Raised LookupFailure).
  Proof. done. Qed.
End Scan.

Section Parse.
  Context {W O E : Type}.
  Variable m : keyword_model W O E.
  Local Notation tuple := (contents (arrays (parser_ops m)) TuplePayload).

  Definition checked p bytes names w kw :=
    matches p bytes /\ signature p names /\ arity p <= 8 /\
    match kw with None => True | Some d => stable_lookup m w d end.

  Definition result p names arg kw w fault : report O problem :=
    match arg ≫= tuple w with
    | None => rejected NeedTuple
    | Some xs =>
      match match kw with None => Some [] | Some d => dictionary m w d end with
      | None => rejected NeedDictionary
      | Some entries => arrange p names xs entries fault
      end
    end.

  Definition permitted w (fault : option nat) :=
    match fault with None => True | Some index => lookup_can_fail m w index end.

  Definition parse_keywords p names arg kw w out after :=
    exists fault, permitted w fault /\
      complete (parser_ops m) (result p names arg kw w fault) w out after.

  Lemma result_bound p names arg kw w fault :
    length (writes (result p names arg kw w fault)) <= length names.
  Proof.
    rewrite /result.
    destruct (arg ≫= tuple w) as [args|]; last by simpl; lia.
    destruct (match kw with None => Some [] | Some d => dictionary m w d end) as [pairs|];
      last by simpl; lia.
    rewrite /arrange. destruct (_ <=? _)%nat; [apply scan_bound|simpl; lia].
  Qed.

  Lemma fits_outputs p names arg kw w out after :
    parse_keywords p names arg kw w out after -> length (writes out) <= length names.
  Proof.
    intros (fault & _ & Hwrites & _). rewrite Hwrites. apply result_bound.
  Qed.

  Lemma positional_only p names t xs w out after :
    length names = arity p -> required p <= length xs <= positional p ->
    tuple w t = Some xs ->
    parse_keywords p names (Some t) None w out after <-> out = accepted xs /\ after = w.
  Proof.
    intros Hlen Hbounds Htuple. rewrite /parse_keywords /result.
    have Ht : (Some t ≫= tuple w) = Some xs by done.
    rewrite Ht. split.
    - intros (fault & _ & Hresult). rewrite (no_keywords _ _ _ _ Hlen Hbounds)
        complete_accepted in Hresult. done.
    - intros Hresult. exists None. split; first done.
      by rewrite (no_keywords _ _ _ _ Hlen Hbounds) complete_accepted.
  Qed.

  Lemma infallible w p names arg kw out after :
    (forall index, ~ lookup_can_fail m w index) ->
    parse_keywords p names arg kw w out after <->
    complete (parser_ops m) (result p names arg kw w None) w out after.
  Proof.
    intros Hsafe. split.
    - intros ([i|] & Hpermit & Hdone); last done. exfalso. by apply (Hsafe i).
    - intros H. by exists None.
  Qed.

  Definition sparse_names := [[120%Z];[121%Z];[122%Z]].
  Definition sparse_result w (x z : O) (out : report O E) after :=
    (out = Report [Some x;None;Some z] (Returned tt) /\ after = w) \/
    (exists e, status out = Raised e /\ raise (parser_ops m) LookupFailure w e after /\
      (writes out = [Some x] \/ writes out = [Some x;None])).

  Lemma sparse_outcomes t d x z w out after :
    tuple w t = Some [x] -> dictionary m w d = Some [(Some [122%Z],z)] ->
    parse_keywords (Pattern 1 2 0) sparse_names (Some t) (Some d) w out after ->
    sparse_result w x z out after.
  Proof.
    intros Ht Hd (fault & _ & Hresult).
    have Hxs : (Some t ≫= tuple w) = Some [x] by done.
    rewrite /result Hxs Hd in Hresult.
    destruct fault as [[|[|i]]|].
    - right. destruct Hresult as [-> [e [He Hraise]]]. by exists e; repeat split; auto.
    - right. destruct Hresult as [-> [e [He Hraise]]]. by exists e; repeat split; auto.
    - left. destruct out as [ws s]. destruct Hresult as [Hws [Hs ->]]. simpl in Hws, Hs.
      by rewrite Hws Hs.
    - left. destruct out as [ws s]. destruct Hresult as [Hws [Hs ->]]. simpl in Hws, Hs.
      by rewrite Hws Hs.
  Qed.
End Parse.
