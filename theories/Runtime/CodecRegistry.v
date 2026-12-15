From Stdlib Require Import List ZArith Bool.
From SnakeEyes.Runtime Require Import Result Calls Text Codecs Indexed Exception.
Import ListNotations.
Local Open Scope Z_scope.

Definition uppercase c := (65 <=? c) && (c <=? 90).
Definition name_character c := uppercase c || ((97 <=? c) && (c <=? 122)) ||
  ((48 <=? c) && (c <=? 57)) || (c =? 46).

(* Search callbacks see a lowercase ASCII name. Keep dots, collapse runs
   of punctuation to one underscore and discard them at either edge. *)
Fixpoint normalize_from (seen punct : bool) (bytes : text) : text :=
  match bytes with
  | [] => []
  | c :: tail =>
      if name_character c then
        (if seen && punct then [95] else []) ++
          (if uppercase c then c + 32 else c) :: normalize_from true false tail
      else normalize_from seen true tail
  end.
Definition normalize := normalize_from false false.
Definition strict_name : text := [115;116;114;105;99;116].
Definition handler_key (name : option text) := match name with Some key => key | None => strict_name end.
Definition utf8_name bytes := exists s, valid_text s /\ encoding_matches UTF8 s bytes.

Example normalize_utf8 : normalize [33;85;84;70;45;32;56;32] = [117;116;102;95;56].
Proof. reflexivity. Qed.
Example normalize_dot : normalize [97;46;66;95;95;67] = [97;46;98;95;99].
Proof. reflexivity. Qed.

Inductive direction := Encode | Decode.
Inductive search_change := Register | Unregister.
Inductive registry_error :=
| NonCallable | NoCodec | SearchPathChanged | BadDescriptor | BadCodecResult.

Record descriptor (O : Type) := {
  holder : O;
  encoder : O;
  decoder : O;
  reader : O;
  writer : O
}.
Arguments holder {O} _.
Arguments encoder {O} _.
Arguments decoder {O} _.
Arguments reader {O} _.
Arguments writer {O} _.

Definition component {O} dir (info : descriptor O) :=
  match dir with Encode => encoder info | Decode => decoder info end.
Definition stream_factory {O} dir (info : descriptor O) :=
  match dir with Encode => writer info | Decode => reader info end.

(* Registry names are already normalized code points. An errors argument
   is a byte string converted from UTF-8 before invoking the target. *)
Inductive argument (O : Type) := ObjectArg (x : O) | EncodingName (key : text) | ErrorName (bytes : text).
Arguments ObjectArg {O} _.
Arguments EncodingName {O} _.
Arguments ErrorName {O} _.
Definition optional_errors {O} (errors : option text) : list (argument O) :=
  match errors with None => [] | Some bytes => [ErrorName bytes] end.

Record registry_model (W O E : Type) := {
  calls : call_model W O E;
  arrays : array_model W O E;
  none_object : O;
  search_path : W -> list O;
  cache : W -> text -> option O;
  handlers : W -> text -> option O;
  (* Registry edits commit before old handlers or cache entries are
     released. A finalizer can change the registry again. *)
  edit_path : search_change -> O -> W -> api_result unit E -> W -> Prop;
  drop_cache : W -> option E -> W -> W -> Prop;
  set_handler : text -> O -> W -> api_result unit E -> W -> Prop;
  get_handler : text -> W -> api_result O E -> W -> Prop;
  prepare_key : text -> W -> api_result unit E -> W -> Prop;
  set_cache : text -> O -> W -> api_result unit E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop;
  clear_error : E -> W -> W -> Prop;
  failure : registry_error -> W -> E -> W -> Prop;
  (* The callback relation includes preparing arguments and disposing
     of them. A lookup of incrementalencoder or incrementaldecoder can
     itself invoke a descriptor. *)
  invoke_codec : O -> list (argument O) -> W -> api_result O E -> W -> Prop;
  incremental_factory : direction -> O -> W -> api_result O E -> W -> Prop;
  conversion_note : direction -> text -> E -> W -> E -> W -> Prop
}.
Arguments calls {W O E} _.
Arguments arrays {W O E} _.
Arguments none_object {W O E} _.
Arguments search_path {W O E} _.
Arguments cache {W O E} _.
Arguments handlers {W O E} _.
Arguments edit_path {W O E} _.
Arguments drop_cache {W O E} _.
Arguments set_handler {W O E} _.
Arguments get_handler {W O E} _.
Arguments prepare_key {W O E} _.
Arguments set_cache {W O E} _.
Arguments release {W O E} _.
Arguments clear_error {W O E} _.
Arguments failure {W O E} _.
Arguments invoke_codec {W O E} _.
Arguments incremental_factory {W O E} _.
Arguments conversion_note {W O E} _.

Definition indicator {A E} (out : api_result A E) :=
  match out with Returned _ => None | Raised e => Some e end.

Section Registry.
  Context {W O E : Type}.
  Variable model : registry_model W O E.

  Definition callable w f :=
    match dispatch (calls model) w f with NotCallable => false | _ => true end.

  Definition rejected {A} why w (out : api_result A E) after :=
    exists e, out = Raised e /\ failure model why w e after.

  Definition register f w out after :=
    if callable w f then
      edit_path model Register f w out after /\
      match out with
      | Returned _ => search_path model after = search_path model w ++ [f] /\
                      cache model after = cache model w
      | Raised _ => True
      end
    else rejected NonCallable w out after.

  (* Unregister removes the first identical entry. An absent function
     is a no-op and does not invalidate the cache. *)
  Definition unregister f w out after :=
    (~ In f (search_path model w) /\ out = Returned tt /\ after = w) \/
    (exists prefix suffix committed,
       search_path model w = prefix ++ f :: suffix /\ ~ In f prefix /\
       edit_path model Unregister f w out committed /\
       (match out with
        | Returned _ => search_path model committed = prefix ++ suffix
        | Raised _ => True
        end) /\
       (forall key, cache model committed key = None) /\
       drop_cache model w (indicator out) committed after).

  Definition change_path op := match op with Register => register | Unregister => unregister end.

  Lemma unregister_absent f w out after :
    ~ In f (search_path model w) -> unregister f w out after -> out = Returned tt /\ after = w.
  Proof.
    intros Habsent [[_ H]|[prefix [suffix [mid [Hpath _]]]]]; [assumption|].
    exfalso. apply Habsent. rewrite Hpath. apply in_or_app. right. left. reflexivity.
  Qed.

  Definition drop_old (old : option O) w after :=
    clear_effect (fun x => release model x None) old w after.

  Definition register_error name f w out after :=
    if callable w f then
      exists committed, set_handler model name f w out committed /\
        match out with
        | Returned _ => utf8_name name /\ handlers model committed name = Some f /\
                        drop_old (handlers model w name) committed after
        | Raised _ => after = committed
        end
    else rejected NonCallable w out after.

  Definition lookup_error name w out after :=
    let key := handler_key name in
    get_handler model key w out after /\
    match out with
    | Returned f => utf8_name key /\ handlers model w key = Some f /\ after = w
    | Raised _ => True
    end.

  Lemma fresh_handler name f w mid result after :
    handlers model w name = None -> register_error name f w (Returned tt) mid ->
    lookup_error (Some name) mid (Returned result) after -> result = f /\ after = mid.
  Proof.
    intros Hfresh Hreg [_ [_ [Hlookup ->]]]. unfold register_error in Hreg.
    destruct (callable w f).
    - destruct Hreg as [committed [_ [_ [Hstored Hrelease]]]].
      rewrite Hfresh in Hrelease. change (mid = committed) in Hrelease.
      subst. simpl in Hlookup. split; congruence.
    - destruct Hreg as [e [H _]]. discriminate.
  Qed.

  Definition info_at w obj (info : descriptor O) :=
    holder info = obj /\ contents (arrays model) TuplePayload w obj =
      Some [encoder info; decoder info; reader info; writer info].

  Definition callback f args w out after :=
    invoke_codec model f args w out after /\
    match out with
    | Raised _ => True
    | Returned _ => callable w f = true /\
        Forall (fun arg => match arg with ErrorName bytes => utf8_name bytes | _ => True end) args
    end.

  Definition search_one f key w out after :=
    exists mid, callback f [EncodingName key] w out mid /\
                release model f (indicator out) mid after.

  Definition publish key info w out after :=
    exists status mid, set_cache model key (holder info) w status mid /\
    match status with
    | Returned _ => out = Returned info /\ cache model mid key = Some (holder info) /\
                    drop_old (cache model w key) mid after
    | Raised e => out = Raised e /\ release model (holder info) (Some e) mid after
    end.

  (* Snapshot only the initial length. Fetch each callable from the
     current path after previous callbacks and their cleanup. *)
  Fixpoint search key (i count : nat) (w : W) (out : api_result (descriptor O) E) after : Prop :=
    match count with
    | 0%nat => rejected NoCodec w out after
    | S remaining =>
        match nth_error (search_path model w) i with
        | None => rejected SearchPathChanged w out after
        | Some f =>
            exists raw mid, search_one f key w raw mid /\
            match raw with
            | Raised e => out = Raised e /\ after = mid
            | Returned obj =>
                (obj = none_object model /\ search key (S i) remaining mid out after) \/
                (obj <> none_object model /\
                  ((exists info, info_at mid obj info /\ publish key info mid out after) \/
                   ((forall info, ~ info_at mid obj info) /\
                     exists e failed, failure model BadDescriptor mid e failed /\
                       out = Raised e /\ release model obj (Some e) failed after)))
            end
        end
    end.

  Definition lookup name w out after :=
    let key := normalize name in
    exists prepared ready, prepare_key model key w prepared ready /\
    match prepared with
    | Raised e => out = Raised e /\ after = ready
    | Returned _ =>
        match cache model ready key with
        | Some obj => exists info, info_at ready obj info /\ out = Returned info /\ after = ready
        | None => search key 0 (length (search_path model ready)) ready out after
        end
    end.

  (* KnownEncoding clears every lookup exception, including exceptions
     raised by search functions. Clearing can run further callbacks. *)
  Definition known name w (out : api_result bool E) after :=
    exists raw mid, lookup name w raw mid /\
      match raw with
      | Raised e => out = Returned false /\ clear_error model e mid after
      | Returned info => out = Returned true /\ release model (holder info) None mid after
      end.

  Lemma known_total name w out after : known name w out after -> exists b, out = Returned b.
  Proof. intros [[info|e] [mid [_ [-> _]]]]; eauto. Qed.

  Lemma known_false name w after :
    known name w (Returned false) after ->
    exists e mid, lookup name w (Raised e) mid /\ clear_error model e mid after.
  Proof.
    intros [[info|e] [mid [Hlook [Heq Hclear]]]]; [discriminate|]. eauto.
  Qed.
End Registry.

Section Conversion.
  Context {W O E : Type}.
  Variable model : registry_model W O E.

  Definition using_codec name (action : descriptor O -> W -> api_result O E -> W -> Prop)
      w out after :=
    exists raw mid, lookup model name w raw mid /\
    match raw with
    | Raised e => out = Raised e /\ after = mid
    | Returned info =>
        exists built, action info mid out built /\ release model (holder info) (indicator out) built after
    end.

  Definition select dir name :=
    using_codec name (fun info w out mid => out = Returned (component dir info) /\ mid = w).

  Lemma select_result dir name w result after :
    select dir name w (Returned result) after ->
    exists info mid, lookup model name w (Returned info) mid /\
      result = component dir info /\ release model (holder info) None mid after.
  Proof.
    intros [[info|e] [mid [Hlookup Haction]]].
    - destruct Haction as [built [[Heq ->] Hrelease]]. injection Heq as ->. eauto.
    - destruct Haction as [H _]. discriminate.
  Qed.

  Definition stream dir name obj errors :=
    using_codec name (fun info => callback model (stream_factory dir info)
      (ObjectArg obj :: optional_errors errors)).

  Definition incremental dir name errors :=
    using_codec name (fun info w out after =>
      exists factory mid, incremental_factory model dir (holder info) w factory mid /\
        match factory with
        | Raised e => out = Raised e /\ after = mid
        | Returned f => exists built, callback model f (optional_errors errors) mid out built /\
                                     release model f (indicator out) built after
        end).

  Definition release_both first second err w after :=
    exists mid, release model first err w mid /\ release model second err mid after.

  (* Only the shape of the tuple is checked. The second item need not
     be an integer. Take a reference to the first before cleanup. *)
  Definition conversion_result dir f pair w out after :=
    match contents (arrays model) TuplePayload w pair with
    | Some [result;_] => out = Returned result /\ release_both f pair None w after
    | _ => exists e mid, failure model BadCodecResult w e mid /\ out = Raised e /\
        match dir with
        | Encode => release_both pair f (Some e) mid after
        | Decode => release_both f pair (Some e) mid after
        end
    end.

  Definition convert dir name x errors w out after :=
    exists target ready, select dir name w target ready /\
      match target with
      | Raised e => out = Raised e /\ after = ready
      | Returned f =>
          exists raw mid,
            callback model f (ObjectArg x :: optional_errors errors) ready raw mid /\
            match raw with
            | Raised err => exists e noted,
                conversion_note model dir name err mid e noted /\
                out = Raised e /\ release model f (Some e) noted after
            | Returned obj => conversion_result dir f obj mid out after
            end
      end.

  Lemma convert_result dir name x errors w result after :
    convert dir name x errors w (Returned result) after ->
    exists f ready pair mid consumed, select dir name w (Returned f) ready /\
      callback model f (ObjectArg x :: optional_errors errors) ready (Returned pair) mid /\
      contents (arrays model) TuplePayload mid pair = Some [result;consumed] /\
      release_both f pair None mid after.
  Proof.
    intros [[f|e] [ready [Hselect Huse]]]; [|destruct Huse as [H _]; discriminate].
    destruct Huse as [[pair|err] [mid [Hcallback Hres]]];
      [|destruct Hres as [e [noted [_ [H _]]]]; discriminate].
    unfold conversion_result in Hres.
    destruct (contents (arrays model) TuplePayload mid pair) as [[|a [|b [|c rest]]]|] eqn:Hpair;
      try (destruct Hres as [e [built [_ [H _]]]]; discriminate).
    destruct Hres as [Heq Hdrop]. injection Heq as ->. eauto 10.
  Qed.
End Conversion.
