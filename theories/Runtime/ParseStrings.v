From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Indexed BufferLayout
  BufferAccess StringBuffers ParseArgs ParseUnits.
Local Open Scope Z_scope.

Inductive family := TextOnly | Nullable | Binary.
Record format := Format { accepts : family; counted : bool }.

Definition spelling a : text :=
  (match accepts a with TextOnly => 115 | Nullable => 122 | Binary => 121 end) ::
  if counted a then [35] else [].

Inductive source := NullInput | UnicodeInput | BinaryInput | WrongInput.
Inductive issue := NeedText | NeedSimpleBuffer | EmbeddedTextZero | EmbeddedByteZero.

(* B names a storage allocation. None at the outer level means "leave
   the output alone". Inside a write, None for the pointer means NULL
   and None for the count means "do not write the count". *)
Definition write (B : Type) := (option B * option Z)%type.
Definition cleared {B} : write B := (None,None).
Definition publish {B} a (p : option B) n : write B :=
  (p, if counted a then Some n else None).
Definition stop {B E} (partial : option (write B)) (e : E) : unit_result (write B) E :=
  Raised (partial,e).
Definition complete {B E} (y : write B) : unit_result (write B) E := Returned (y,false).

Record string_model (W O B K T E : Type) := Strings {
  arguments : parser W O E;
  views : buffer_model W O B E;
  exports : access_model W O B K T E;
  is_none : O -> bool;
  report : issue -> O -> W -> E -> W -> Prop;
  (* Length up to the first zero, read after release. None means the
     necessary readable C string is unavailable. Counted units never
     consult this observation. *)
  strlen : W -> B -> option Z
}.
Arguments Strings {W O B K T E} _ _ _ _ _ _.
Arguments arguments {W O B K T E} _.
Arguments views {W O B K T E} _.
Arguments exports {W O B K T E} _.
Arguments is_none {W O B K T E} _.
Arguments report {W O B K T E} _.
Arguments strlen {W O B K T E} _.

Definition choose a (none unicode : bool) :=
  match accepts a with
  | Binary => BinaryInput
  | TextOnly | Nullable =>
      if match accepts a with Nullable => none | _ => false end then NullInput
      else if unicode then UnicodeInput
      else if counted a then BinaryInput else WrongInput
  end.

Definition projection {T O B} (i : issued T O B) :=
  (base_id (contents i),byte_count (layout (contents i))).

Definition writes {B E} (r : unit_result (write B) E) :=
  match r with Returned (y,_) => Some y | Raised (y,_) => y end.

Inductive counted_reply {B E} : unit_result (write B) E -> Prop :=
  | Measured p n : counted_reply (complete (p,Some n))
  | Unwritten e : counted_reply (stop None e)
  | Cleared e : counted_reply (stop (Some cleared) e).

Definition measured {B E} (r : unit_result (write B) E) :=
  match r with
  | Returned ((_,Some n),_) => n
  | _ => -1
  end.

Section ParseStrings.
  Context {W O B K T E : Type}.
  Variable m : string_model W O B K T E.
  Local Notation access := (exports m).
  Local Notation tm := (strings (codecs (views m))).
  Local Notation conversion := (effect W (write B * bool) (option (write B) * E)).

  Definition route a x w :=
    choose a (is_none m x) (BufferAccess.present (payload tm w x)).

  (* convertbuffer first clears the caller's pointer, even on a type
     error. A release slot on the original argument rejects the call
     before acquisition. A redirected view may have a different owner. *)
  Definition borrow x : effect W (B * Z) E :=
    λ w, match release_slot access w x with
    | Some _ => Effects.reject (report m NeedSimpleBuffer x) w
    | None => chain (acquire access x 0)
        (λ i, cleanup (release access) i (succeed (projection i))) w
    end.

  Lemma borrow_success x w p n after :
    borrow x w (Returned (p,n)) after <->
    release_slot access w x = None /\
      exists i mid, acquire access x 0 w (Returned i) mid /\
        projection i = (p,n) /\ release access i None mid after.
  Proof.
    rewrite /borrow. destruct (release_slot access w x) as [k|].
    - split; [intros (? & H & _)|intros [H _]]; discriminate.
    - rewrite chain_returned. split.
      + intros (i & mid & Hget & ready & [He ->] & Hdrop).
        split; first done. exists i, mid. split; first done. split; [congruence|done].
      + intros [_ (i & mid & Hget & <- & Hdrop)]. exists i, mid.
        split; first done. by exists mid.
  Qed.

  Lemma borrow_failure x w e after :
    borrow x w (Raised e) after <->
    match release_slot access w x with
    | Some _ => report m NeedSimpleBuffer x w e after
    | None => acquire access x 0 w (Raised e) after
    end.
  Proof.
    rewrite /borrow. destruct (release_slot access w x).
    - split; [by intros (z & [= ->] & H)|by intros H; exists e].
    - rewrite chain_raised. split; last by left.
      intros [H|(? & ? & _ & ? & [Hbad _] & _)]; [done|discriminate].
  Qed.

  Definition fail x why partial : conversion :=
    λ w out after, exists e, out = stop partial e /\ report m why x w e after.

  Definition give (y : write B) : conversion := succeed (y,false).

  (* A failed y can already have published the pointer. A failed s
     or z checks for a zero before publishing the Unicode pointer. *)
  Definition finish_text a x (r : B * text) : conversion :=
    if negb (counted a) && existsb (Z.eqb 0) r.2 then
      fail x EmbeddedTextZero None
    else give (publish a (Some r.1) (character_count r.2)).

  Definition finish_bytes a x (r : B * Z) : conversion :=
    λ w out after,
    let y := publish a (Some r.1) r.2 in
    if counted a then give y w out after else
    match strlen m w r.1 with
    | Some n => if n =? r.2 then give y w out after
                else fail x EmbeddedByteZero (Some y) w out after
    | None => False
    end.

  Definition attempt {A} (first : effect W A E) partial
      (next : A -> conversion) : conversion :=
    λ w out after, exists r mid, first w r mid /\
      match r with
      | Returned y => next y mid out after
      | Raised e => out = stop partial e /\ after = mid
      end.

  Definition execute a x path : conversion :=
    match path with
    | NullInput => give (publish a None 0)
    | UnicodeInput => attempt (utf8_view (views m) x) None (finish_text a x)
    | BinaryInput => attempt (borrow x) (Some cleared) (finish_bytes a x)
    | WrongInput => fail x NeedText None
    end.

  Definition convert a x : conversion := λ w, execute a x (route a x w) w.
  Definition borrowed_strings :=
    Units (arguments m) spelling convert (λ _ _ _ _ _, False).

  (* A raw y needs a readable terminator on each admitted borrowing
     path. The count given to y# suffices without that hypothesis. *)
  Definition scan_safe x w :=
    forall p n after, borrow x w (Returned (p,n)) after ->
      exists z, strlen m after p = Some z.

  Definition permitted a x w :=
    match a with Format Binary false => scan_safe x w | _ => True end.

  (* For a later y, check termination in each world that can reach
     that unit. No such obligation arises after an earlier failure. *)
  Fixpoint accessible us xs w : Prop :=
    match us,xs with
    | a::rest,x::tail => permitted a x w /\
        forall y b mid, convert a x w (Returned (y,b)) mid -> accessible rest tail mid
    | _,_ => True
    end.

  Definition safe_inputs t n us w :=
    forall xs ready, preflight borrowed_strings n (length us) t w (Returned xs) ready ->
      accessible us xs ready.

  Lemma single_safe t a x w :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    permitted a x w -> safe_inputs t 1 [a] w.
  Proof.
    intros Ht Hsafe xs ready H.
    rewrite /preflight /borrowed_strings /= Ht in H.
    destruct H as [[= ->] ->]. split; first done. done.
  Qed.

  Lemma counted_response a x w r after :
    counted a = true -> convert a x w r after -> counted_reply r.
  Proof.
    intros Hcount. rewrite /convert /execute.
    destruct (route a x w).
    - rewrite /publish Hcount. intros [-> _]. constructor.
    - intros ([[p data]|e] & mid & Hu & H).
      + rewrite /finish_text /publish Hcount in H. destruct H as [-> _]. constructor.
      + destruct H as [-> _]. constructor.
    - intros ([[p n]|e] & mid & Hb & H).
      + rewrite /finish_bytes /publish Hcount in H. destruct H as [-> _]. constructor.
      + destruct H as [-> _]. constructor.
    - intros (e & -> & _). constructor.
  Qed.

  Lemma unicode_ready a x w p data out after :
    route a x w = UnicodeInput ->
    (forall r mid, utf8_view (views m) x w r mid -> r = Returned (p,data) /\ mid = w) ->
    convert a x w out after -> finish_text a x (p,data) w out after.
  Proof.
    intros Hroute Hview. rewrite /convert Hroute /execute.
    intros (r & mid & Hr & H). by destruct (Hview r mid Hr) as [-> ->].
  Qed.

  Lemma unicode_cached a x w p data s out after :
    route a x w = UnicodeInput ->
    payload tm w x = Some s -> utf8_cache tm w x = Some data ->
    location (views m) UTF8View w x = Some p ->
    convert a x w out after <-> finish_text a x (p,data) w out after.
  Proof.
    intros Hroute Hs Hcache Hp. rewrite /convert Hroute /execute /attempt /utf8_view Hs Hcache.
    split.
    - intros (r & mid & (other & Hother & -> & ->) & H).
      by replace other with p in H by congruence.
    - intros H. exists (Returned (p,data)), w. split; last done. by exists p.
  Qed.

  Lemma cannot_borrow a x w k out after :
    route a x w = BinaryInput -> release_slot access w x = Some k ->
    convert a x w out after <->
    exists e, out = stop (Some cleared) e /\ report m NeedSimpleBuffer x w e after.
  Proof.
    intros Hroute Hrelease. rewrite /convert Hroute /execute /attempt /borrow Hrelease.
    split.
    - intros (r & mid & (e & -> & He) & -> & ->). by exists e.
    - intros (e & -> & He). exists (Raised e), after. split; last done. by exists e.
  Qed.

  Lemma binary_ready a x w p n mid out after :
    route a x w = BinaryInput ->
    (forall r ready, borrow x w r ready -> r = Returned (p,n) /\ ready = mid) ->
    convert a x w out after -> finish_bytes a x (p,n) mid out after.
  Proof.
    intros Hroute Hborrow. rewrite /convert Hroute /execute.
    intros (r & ready & Hr & H). by destruct (Hborrow r ready Hr) as [-> ->].
  Qed.

  Lemma binary_embedded x w p n mid first out after :
    strlen m mid p = Some first -> first ≠ n ->
    (forall r ready, borrow x w r ready -> r = Returned (p,n) /\ ready = mid) ->
    convert (Format Binary false) x w out after ->
    exists e, out = stop (Some (Some p,None)) e /\ report m EmbeddedByteZero x mid e after.
  Proof.
    intros Hscan Hne Hborrow H.
    apply (binary_ready (Format Binary false) x w p n mid out after eq_refl Hborrow) in H.
    by rewrite /finish_bytes /= Hscan (proj2 (Z.eqb_neq first n) Hne) in H.
  Qed.
End ParseStrings.
