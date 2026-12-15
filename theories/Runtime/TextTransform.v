From Stdlib Require Import List ZArith Bool Lia.
Require SnakeEyes.Runtime.Effects.
From SnakeEyes.Runtime Require Import Result Text Indexed Sequence Codecs Representation.
Import ListNotations.
Local Open Scope Z_scope.

Inductive direction := FromLeft | FromRight.

(* No operation needs more than one cut per boundary. Negative limits
   mean unlimited, even for the empty pattern in replace. *)
Definition budget (s : text) (limit : Z) :=
  let all := S (length s) in
  if limit <? 0 then all else Nat.min all (Z.to_nat limit).

Fixpoint first_separator (sep s : text) : text * option text :=
  match s with
  | [] => ([], None)
  | c :: tail =>
      if list_eq_dec Z.eq_dec (firstn (length sep) s) sep
      then ([], Some (skipn (length sep) s))
      else let '(prefix, rest) := first_separator sep tail in (c :: prefix, rest)
  end.

Fixpoint split_explicit (sep : text) (n : nat) (s : text) : list text :=
  match n with
  | O => [s]
  | S n =>
      match first_separator sep s with
      | (prefix, Some suffix) => prefix :: split_explicit sep n suffix
      | (_, None) => [s]
      end
  end.

Definition join_text (sep : text) (pieces : list text) :=
  match pieces with
  | [] => []
  | x :: xs => x ++ flat_map (fun y => sep ++ y) xs
  end.

Lemma split_nonempty sep n s : split_explicit sep n s <> [].
Proof.
  destruct n; simpl; [discriminate|].
  destruct (first_separator sep s) as [prefix [suffix|]]; discriminate.
Qed.

Lemma first_separator_rebuild sep s prefix suffix :
  first_separator sep s = (prefix, Some suffix) -> prefix ++ sep ++ suffix = s.
Proof.
  revert prefix. induction s as [|c tail IH]; intros prefix; [discriminate|].
  simpl. destruct (list_eq_dec Z.eq_dec (firstn (length sep) (c :: tail)) sep) as [H|H].
  - intros Heq. injection Heq as <- <-. simpl. rewrite <- H at 1. apply firstn_skipn.
  - destruct (first_separator sep tail) as [first [rest|]]; [|discriminate].
    intros Heq. injection Heq as <- ->. simpl. f_equal. apply IH. reflexivity.
Qed.

Lemma join_split sep n s : join_text sep (split_explicit sep n s) = s.
Proof.
  revert s. induction n as [|n IH]; intros s; simpl; [apply app_nil_r|].
  destruct (first_separator sep s) as [prefix [suffix|]] eqn:H; [|apply app_nil_r].
  specialize (IH suffix). pose proof (split_nonempty sep n suffix) as Hparts.
  destruct (split_explicit sep n suffix) as [|hd tl]; [contradiction|].
  simpl in *. rewrite <- app_assoc, IH. exact (first_separator_rebuild _ _ _ _ H).
Qed.

(* The whitespace and line break sets in Python differ, e.g. U+001F. *)
Definition linebreak c :=
  if in_dec Z.eq_dec c [10;11;12;13;28;29;30;133;8232;8233] then true else false.
Definition whitespace c :=
  linebreak c || ((8192 <=? c) && (c <=? 8202)) ||
    (if in_dec Z.eq_dec c [9;31;32;160;5760;8239;8287;12288] then true else false).

Fixpoint span (test : Z -> bool) (s : text) : text * text :=
  match s with
  | [] => ([], [])
  | c :: tail => if test c then let '(front, rest) := span test tail in (c :: front, rest)
                 else ([], s)
  end.

Fixpoint split_words (n : nat) (s : text) : list text :=
  match snd (span whitespace s) with
  | [] => []
  | c :: tail =>
      match n with
      | O => [c :: tail]
      | S n => let '(word, rest) := span (fun x => negb (whitespace x)) tail in
               (c :: word) :: split_words n rest
      end
  end.

Definition split_left sep n s :=
  match sep with None => split_words n s | Some delim => split_explicit delim n s end.
Definition reverse_pieces (pieces : list text) := map (@rev Z) (rev pieces).
Definition split_text dir sep limit s :=
  let n := budget s limit in
  match dir with
  | FromLeft => split_left sep n s
  | FromRight => reverse_pieces (split_left (option_map (@rev Z) sep) n (rev s))
  end.

Lemma join_snoc sep pieces piece :
  pieces <> [] -> join_text sep (pieces ++ [piece]) = join_text sep pieces ++ sep ++ piece.
Proof.
  destruct pieces as [|x xs]; [contradiction|]. intros _. simpl.
  rewrite flat_map_app. simpl. rewrite app_nil_r, app_assoc. reflexivity.
Qed.

Lemma reverse_join sep pieces :
  join_text sep (reverse_pieces pieces) = rev (join_text (rev sep) pieces).
Proof.
  induction pieces as [|x xs IH]; [reflexivity|].
  unfold reverse_pieces in *. cbn [rev]. rewrite map_app. simpl map.
  destruct xs as [|y ys].
  - simpl. rewrite !app_nil_r. reflexivity.
  - rewrite join_snoc.
    + etransitivity; [exact (f_equal (fun tail => tail ++ sep ++ rev x) IH)|].
      simpl. rewrite <- app_assoc, !rev_app_distr, rev_involutive, app_assoc.
      reflexivity.
    + cbn [rev]. rewrite map_app. intros H. apply app_eq_nil in H. destruct H as [_ H].
      discriminate.
Qed.

Lemma join_split_direction dir sep limit s :
  join_text sep (split_text dir (Some sep) limit s) = s.
Proof.
  destruct dir; unfold split_text, split_left.
  - apply join_split.
  - cbn [option_map]. rewrite reverse_join, join_split, rev_involutive. reflexivity.
Qed.

Definition partition_left sep s :=
  match first_separator sep s with
  | (prefix, Some suffix) => [prefix;sep;suffix]
  | (_, None) => [s;[];[]]
  end.
Definition partition_text dir sep s :=
  match dir with
  | FromLeft => partition_left sep s
  | FromRight => reverse_pieces (partition_left (rev sep) (rev s))
  end.

Lemma join_partition_left sep s : join_text [] (partition_left sep s) = s.
Proof.
  unfold partition_left. destruct (first_separator sep s) as [prefix [suffix|]] eqn:H.
  - simpl. rewrite app_nil_r. exact (first_separator_rebuild _ _ _ _ H).
  - simpl. apply app_nil_r.
Qed.

Lemma join_partition dir sep s : join_text [] (partition_text dir sep s) = s.
Proof.
  destruct dir; unfold partition_text.
  - apply join_partition_left.
  - rewrite reverse_join, join_partition_left, rev_involutive. reflexivity.
Qed.

(* Accumulate the current line in reverse order. CRLF is one line
   break. A break at the very end never adds an extra empty line. *)
Fixpoint lines (keep : bool) (front s : text) : list text :=
  match s with
  | [] => match front with [] => [] | _ => [rev front] end
  | 13 :: 10 :: tail => rev (if keep then 10 :: 13 :: front else front) :: lines keep [] tail
  | c :: tail => if linebreak c then rev (if keep then c :: front else front) :: lines keep [] tail
                 else lines keep (c :: front) tail
  end.

Fixpoint insert_between (n : nat) (new s : text) : text :=
  match n with
  | O => s
  | S n => new ++ match s with [] => [] | c :: tail => c :: insert_between n new tail end
  end.

Definition replace_text old new limit s :=
  match old with
  | [] => insert_between (budget s limit) new s
  | _ => join_text new (split_explicit old (budget s limit) s)
  end.

Lemma replace_same old limit s : replace_text old old limit s = s.
Proof.
  unfold replace_text. destruct old as [|c old]; [|apply join_split].
  generalize (budget s limit). intros n. revert s. induction n; intros s; [reflexivity|].
  destruct s; simpl; [reflexivity|]. f_equal. apply IHn.
Qed.

Example split_overlap :
  split_text FromRight (Some [97;97]) (-1) [97;97;97] = [[97];[]].
Proof. reflexivity. Qed.
Example zero_split :
  split_text FromLeft None 0 [160;32;97;32;98;32] = [[97;32;98;32]].
Proof. reflexivity. Qed.
Example missing_separator :
  partition_text FromRight [98] [97] = [[];[];[97]].
Proof. reflexivity. Qed.
Example keep_breaks :
  lines true [] [13;10;97;8232;10] = [[13;10];[97;8232];[10]].
Proof. reflexivity. Qed.
Example insert_empty :
  replace_text [] [0] (-2) [97;98] = [0;97;0;98;0].
Proof. reflexivity. Qed.

(* For a stable table these describe the result of integer-key lookup.
   Keep corresponds to a missing key (any LookupError). Undefined is an
   explicit None, handled according to the C API's errors argument. *)
Inductive mapping_value :=
| Keep | Undefined | Ordinal (n : Z) | Substitute (s : text) | Invalid.
Inductive undefined_policy := Strict | Ignore | Replace.

Definition mapped policy c value : option text :=
  match value with
  | Keep => Some [c]
  | Undefined => match policy with Strict => None | Ignore => Some [] | Replace => Some [65533] end
  | Ordinal n => if (0 <=? n) && (n <=? 1114111) then Some [n] else None
  | Substitute s => Some s
  | Invalid => None
  end.

Fixpoint translate_text (lookup : Z -> mapping_value) policy (s : text) : option text :=
  match s with
  | [] => Some []
  | c :: tail =>
      match mapped policy c (lookup c), translate_text lookup policy tail with
      | Some front, Some rest => Some (front ++ rest)
      | _, _ => None
      end
  end.

Example translate_ignore :
  translate_text (fun c => if c =? 97 then Undefined else Keep) Ignore [97;98] = Some [98].
Proof. reflexivity. Qed.

(* Parse the positional %s, %r, %a fragment, including escaped percents.
   Mapping keys, width, precision and numeric conversions are delegated to
   the full formatting relation. A dangling percent cannot succeed. *)
Inductive format_part := Literal (c : Z) | Convert (op : rendering) | Incomplete.
Fixpoint simple_format (s : text) : option (list format_part) :=
  match s with
  | [] => Some []
  | [37] => Some [Incomplete]
  | 37 :: c :: tail =>
      match c with
      | 37 => option_map (cons (Literal 37)) (simple_format tail)
      | 115 => option_map (cons (Convert Str)) (simple_format tail)
      | 114 => option_map (cons (Convert Repr)) (simple_format tail)
      | 97 => option_map (cons (Convert Ascii)) (simple_format tail)
      | _ => None
      end
  | c :: tail => option_map (cons (Literal c)) (simple_format tail)
  end.

Example escaped_percent : simple_format [37;37;37;115] = Some [Literal 37;Convert Str].
Proof. reflexivity. Qed.

Inductive transform_failure := EmptySeparator | NonStringItem.

Record transform_model (W O E : Type) := {
  rendering_ops : render_model W O E;
  arrays : array_model W O E;
  sequences : sequence_ops W O E;
  make_parts : array_kind -> list text -> W -> api_result O E -> W -> Prop;
  reject : transform_failure -> W -> E -> W -> Prop;
  release_temp : O -> option E -> W -> W -> Prop;

  (* These effects include exceptional paths, temporary buffers and
     arbitrary re-entry. The laws below refine successful results. *)
  format_effect : O -> O -> W -> api_result O E -> W -> Prop;
  mapping_argument : W -> O -> bool;
  decimal_digits : W -> O -> text -> Prop;
  finish_format : text -> W -> O -> W -> Prop;
  translate_effect : O -> O -> option text -> W -> api_result O E -> W -> Prop;
  (* Some certifies stability for the whole operation. Dynamic mappings
     and custom error handlers need only satisfy translate_effect. *)
  stable_table : W -> O -> option (Z -> mapping_value);
  known_handler : W -> option text -> option undefined_policy
}.
Arguments rendering_ops {W O E} _.
Arguments arrays {W O E} _.
Arguments sequences {W O E} _.
Arguments make_parts {W O E} _.
Arguments reject {W O E} _.
Arguments release_temp {W O E} _.
Arguments format_effect {W O E} _.
Arguments mapping_argument {W O E} _.
Arguments decimal_digits {W O E} _.
Arguments finish_format {W O E} _.
Arguments translate_effect {W O E} _.
Arguments stable_table {W O E} _.
Arguments known_handler {W O E} _.

Definition text_ops {W O E} (model : transform_model W O E) :=
  strings (codecs (rendering_ops model)).
Definition pending {O E} (out : api_result O E) :=
  Effects.pending out.
Definition join_message : text :=
  [99;97;110;32;111;110;108;121;32;106;111;105;110;32;97;110;32;105;116;101;114;97;98;108;101].

Section Transform.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Let tm := text_ops model.
  Let ops := sequences model.

  Definition optional_text w (x : option O) (s : option text) :=
    match x, s with
    | Some obj, Some data => string_view tm w obj data
    | None, None => True
    | _, _ => False
    end.

  Definition array_kind_of w obj :=
    if exact ops ListPayload w obj then ListPayload else TuplePayload.

  Definition parts_view kind w obj pieces :=
    exact ops kind w obj = true /\ array_kind_of w obj = kind /\
    exists items, contents (arrays model) kind w obj = Some items /\
                  Forall2 (string_view tm w) items pieces.

  Definition emit kind pieces w out after :=
    make_parts model kind pieces w out after /\
    match out with
    | Returned obj => parts_view kind after obj pieces
    | Raised _ => True
    end.

  Definition invalid_separator w (out : api_result O E) after :=
    exists e, out = Raised e /\ reject model EmptySeparator w e after.

  Definition split_call dir x sep limit s w out after :=
    optional_text after x sep /\
    match sep with
    | Some [] => invalid_separator w out after
    | _ => emit ListPayload (split_text dir sep limit s) w out after
    end.

  Definition partition_call dir sep s :=
    match sep with
    | [] => invalid_separator
    | _ => emit TuplePayload (partition_text dir sep s)
    end.
  Definition splitlines_call (flag : Z) s := emit ListPayload (lines (negb (flag =? 0)) [] s).

  Definition replace_call x old new limit s :=
    if (limit =? 0) || (character_count s <? character_count old)
    then from_object tm x s else build tm (replace_text old new limit s).

  (* PySequence_Fast can consume an arbitrary iterator. The materialized
     list is released on success and failure, even for an invalid item.
     Exact singleton strings can be returned by identity. *)
  Definition assemble items data w out after :=
    let build_result := build tm data w out after in
    match items with
    | [x] => if exact_string tm w x then out = Returned x /\ after = w else build_result
    | _ => build_result
    end.

  Inductive join_items (sep : text) (seq : O) (items : list O) (w : W)
    : api_result O E -> W -> Prop :=
  | BadItem item e mid after :
      In item items -> payload tm w item = None ->
      reject model NonStringItem w e mid ->
      release_temp model seq (Some e) mid after ->
      join_items sep seq items w (Raised e) after
  | JoinStrings pieces out mid after :
      Forall2 (string_view tm w) items pieces ->
      assemble items (join_text sep pieces) w out mid ->
      release_temp model seq (pending out) mid after ->
      (match out with
       | Returned result => string_view tm after result (join_text sep pieces)
       | Raised _ => True
       end) ->
      join_items sep seq items w out after.

  Definition join_call (sep : option text) x w out after :=
    exists raw mid, fast ops x join_message w raw mid /\
      match raw with
      | Raised e => out = Raised e /\ after = mid
      | Returned seq =>
          let kind := array_kind_of mid seq in
          exists items, contents (arrays model) kind mid seq = Some items /\
            join_items (match sep with None => [32] | Some s => s end) seq items mid out after
      end.

  Lemma same_parts w items xs ys :
    Forall2 (string_view tm w) items xs ->
    Forall2 (string_view tm w) items ys -> xs = ys.
  Proof.
    intros H. revert ys. induction H as [|x s items xs [Hs _] H IH]; intros ys Hys.
    - inversion Hys; reflexivity.
    - inversion Hys as [|x' t items' ts [Ht _] Hrest]; subst.
      f_equal; [congruence|auto].
  Qed.

  Lemma join_parts kind sep x w pieces y after :
    parts_view kind w x pieces ->
    join_call (Some sep) x w (Returned y) after ->
    string_view tm after y (join_text sep pieces).
  Proof.
    intros [Hexact [Hkind [items [Hitems Hpieces]]]] [raw [mid [Hfast Hj]]].
    assert (Hinput : fast_input ops w x = true).
    { unfold fast_input. destruct kind; rewrite Hexact; [reflexivity|apply orb_true_r]. }
    unfold fast in Hfast. rewrite Hinput in Hfast. destruct Hfast as [-> ->].
    rewrite Hkind in Hj. destruct Hj as [objects [Ho Hj]].
    rewrite Hitems in Ho. injection Ho as <-.
    inversion Hj as [|texts out built final Htexts _ _ Hresult]; subst.
    rewrite (same_parts _ _ _ _ Hpieces Htexts). exact Hresult.
  Qed.

  Lemma partition_join dir sep s w parts mid y after :
    partition_call dir sep s w (Returned parts) mid ->
    join_call (Some []) parts mid (Returned y) after ->
    string_view tm after y s.
  Proof.
    intros Hpartition Hjoined. destruct sep as [|c sep].
    - destruct Hpartition as [e [Hbad _]]. discriminate.
    - destruct Hpartition as [_ Hparts].
      pose proof (join_parts _ _ _ _ _ _ _ Hparts Hjoined) as H.
      rewrite join_partition in H. exact H.
  Qed.

  Lemma split_join dir x sep limit s w parts mid y after :
    split_call dir (Some x) (Some sep) limit s w (Returned parts) mid ->
    join_call (Some sep) parts mid (Returned y) after ->
    string_view tm after y s.
  Proof.
    intros [_ Hsplit] Hjoined. destruct sep as [|c sep].
    - destruct Hsplit as [e [Hbad _]]. discriminate.
    - destruct Hsplit as [_ Hparts]. pose proof (join_parts _ _ _ _ _ _ _ Hparts Hjoined) as H.
      rewrite join_split_direction in H. exact H.
  Qed.
End Transform.

Section CallbackTransforms.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Let tm := text_ops model.
  Let rm := rendering_ops model.

  (* Fast paths for an exact str passed to %s and for an exact int bypass
     the normal rendering protocol. Other conversions can call Python. *)
  Definition conversion op arg w data after :=
    if match op with Str => exact_string tm w arg | _ => false end
    then string_view tm w arg data /\ after = w
    else if exact_integer rm w arg then decimal_digits model w arg data /\ after = w
    else exists obj mid, render rm op (Some arg) w (Returned obj) mid /\
         string_view tm mid obj data /\ release_temp model obj None mid after.

  Inductive format_trace (spare : bool) :
    list format_part -> list O -> W -> text -> W -> Prop :=
  | EndFormat args w : args = [] \/ spare = true -> format_trace spare [] args w [] w
  | WriteLiteral c rest args w data after :
      format_trace spare rest args w data after ->
      format_trace spare (Literal c :: rest) args w (c :: data) after
  | WriteValue op rest arg args w mid after field data :
      conversion op arg w field mid ->
      format_trace spare rest args mid data after ->
      format_trace spare (Convert op :: rest) (arg :: args) w (field ++ data) after.

  Definition percent_format fmt args s w out after :=
    format_effect model fmt args w out after /\
    match out with
    | Raised _ => True
    | Returned result =>
        exists data, string_view tm after result data /\
          match simple_format s with
          | None => True
          | Some parts =>
              let '(values, spare) :=
                match contents (arrays model) TuplePayload w args with
                | Some values => (values, false)
                | None => ([args], match payload tm w args with
                                   | Some _ => false | None => mapping_argument model w args end)
                end in
              exists mid, format_trace spare parts values w data mid /\
                          finish_format model data mid result after
          end
    end.

  Lemma percent_exact fmt arg s w y after :
    string_view tm w arg s -> exact_string tm w arg = true ->
    contents (arrays model) TuplePayload w arg = None ->
    percent_format fmt arg [37;115] w (Returned y) after ->
    string_view tm after y s.
  Proof.
    intros [Hs _] Hexact Htuple [_ [data [Hdata Htrace]]].
    simpl in Htrace. rewrite Htuple, Hs in Htrace.
    destruct Htrace as [mid [Htrace _]].
    inversion Htrace as [| |op rest x args initial step final field tail Hconv Htail]; subst.
    inversion Htail; subst. unfold conversion in Hconv. simpl in Hconv. rewrite Hexact in Hconv.
    destruct Hconv as [[Heq _] _]. rewrite Hs in Heq. injection Heq as ->.
    rewrite app_nil_r in Hdata. exact Hdata.
  Qed.

  (* CPython recognizes the byte string "ignore" before consulting the
     codec registry. NULL resolves to "strict" via that registry. *)
  Definition translation_policy w errors :=
    match errors with
    | Some [105;103;110;111;114;101] => Some Ignore
    | _ => known_handler model w errors
    end.

  Definition translate_call x table errors s w out after :=
    match s with
    | [] => from_object tm x [] w out after
    | _ =>
        translate_effect model x table errors w out after /\
        match out with
        | Raised _ => True
        | Returned obj =>
            exists data, string_view tm after obj data /\
              match stable_table model w table, translation_policy w errors with
              | Some lookup, Some policy => translate_text lookup policy s = Some data
              | _, _ => True
              end
        end
    end.

  Lemma translate_known x table errors c tail w lookup policy obj after :
    stable_table model w table = Some lookup ->
    translation_policy w errors = Some policy ->
    translate_call x table errors (c :: tail) w (Returned obj) after ->
    exists data, translate_text lookup policy (c :: tail) = Some data /\
                 string_view tm after obj data.
  Proof.
    intros Htable Hpolicy [_ [data [Hobj Hdata]]].
    rewrite Htable, Hpolicy in Hdata. exists data. auto.
  Qed.
End CallbackTransforms.

Section Composition.
  Context {W O E : Type}.
  Variable model : transform_model W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Let tm := text_ops model.

  Definition rejoin_action dir y sep limit s :=
    Effects.chain (split_call model dir (Some y) (Some sep) limit s)
      (fun parts => Effects.cleanup release parts (join_call model (Some sep) parts)).

  Definition yields_text (s : text) (out : api_result O E) after :=
    match out with Returned result => string_view tm after result s | Raised _ => True end.

  (* The caller keeps the joined string alive while releasing the
     temporary list. An implementation supplies stability of that view. *)
  Definition release_preserves_joined :=
    forall parts sep mid result built after s,
      join_call model (Some sep) parts mid (Returned result) built ->
      string_view tm built result s -> release parts None built after ->
      string_view tm after result s.

  Lemma rejoin_text dir y sep limit s w out after :
    release_preserves_joined -> rejoin_action dir y sep limit s w out after ->
    yields_text s out after.
  Proof.
    intros Hstable Haction. destruct out as [result|e]; [|exact I].
    apply Effects.chain_returned in Haction.
    destruct Haction as [parts [mid [Hsplit [built [Hjoin Hrelease]]]]].
    eapply Hstable; [exact Hjoin|eapply split_join; eassumption|exact Hrelease].
  Qed.

  Lemma percent_string fmt arg s w out after :
    string_view tm w arg s -> exact_string tm w arg = true ->
    contents (arrays model) TuplePayload w arg = None ->
    percent_format model fmt arg [37;115] w out after -> yields_text s out after.
  Proof. destruct out; intros; [eapply percent_exact; eassumption|exact I]. Qed.
End Composition.
