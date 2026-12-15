From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs StringBuffers
  BufferLayout BufferExports BufferAccess ParseArgs ParseUnits ParseStrings.
Local Open Scope Z_scope.

Inductive format := TextBuffer | OptionalBuffer | ReadBuffer | WriteBuffer.
Definition spelling a : text :=
  [match a with TextBuffer => 115 | OptionalBuffer => 122
              | ReadBuffer => 121 | WriteBuffer => 119 end;42].

Inductive path := FillNull | FillUTF8 | Request (write : bool).
Definition flags (write : bool) : Z := if write then 1 else 0.

(* Only real exports have tickets. PyBuffer_FillInfo on text owns a
   reference to the string. On None it initializes an ownerless view. *)
Inductive view (T O B : Type) :=
  | NullView
  | TextView (owner : O) (base : B) (bytes : text)
  | Exported (i : issued T O B).
Arguments NullView {T O B}.
Arguments TextView {T O B} _ _ _.
Arguments Exported {T O B} _.

Record view_model (W O B K T E : Type) := Views {
  sources : string_model W O B K T E;
  clear_error : E -> W -> W -> Prop;
  need_writable : O -> W -> E -> W -> Prop;
  text_hook : K -> O -> B -> text -> option E -> W -> W -> Prop
}.
Arguments Views {W O B K T E} _ _ _ _.
Arguments sources {W O B K T E} _.
Arguments clear_error {W O B K T E} _.
Arguments need_writable {W O B K T E} _.
Arguments text_hook {W O B K T E} _.

Definition register {Y E} (r : api_result Y E) : unit_result Y E :=
  match r with Returned y => Returned (y,true) | Raised e => Raised (None,e) end.

Definition route {W O B K T E} (m : view_model W O B K T E) a x w :=
  let s := sources m in
  let text_or_export :=
    if present (payload (strings (codecs (views s))) w x) then FillUTF8 else Request false in
  match a with
  | ReadBuffer => Request false
  | WriteBuffer => Request true
  | TextBuffer => text_or_export
  | OptionalBuffer => if is_none s x then FillNull else text_or_export
  end.

Section Views.
  Context {W O B K T E : Type}.
  Variable m : view_model W O B K T E.
  Local Notation s := (sources m).
  Local Notation access := (exports s).
  Local Notation output := (view T O B).

  (* A failed PyBUF_WRITABLE request is followed by PyErr_Clear.
     Dropping the original exception can reenter the runtime before
     seterror constructs the parser's exception. *)
  Definition request write x : effect W output E :=
    λ w out after, match out with
    | Returned (Exported i) => acquire access x (flags write) w (Returned i) after
    | Returned _ => False
    | Raised e =>
        if write then
          exists prior failed ready, acquire access x 1 w (Raised prior) failed /\
            clear_error m prior failed ready /\ need_writable m x ready e after
        else acquire access x 0 w (Raised e) after
    end.

  Definition obtain action x : effect W output E :=
    match action with
    | FillNull => succeed NullView
    | FillUTF8 => chain (utf8_view (views s) x)
        (λ bytes, succeed (TextView x bytes.1 bytes.2))
    | Request write => request write x
    end.

  Definition convert a x w out after :=
    exists r, out = register r /\ obtain (route m a x w) x w r after.

  (* A text subtype may have a release slot. Resolve it on the actual
     owner in the state at release, even though FillInfo never called
     its acquisition slot. *)
  Definition release_view (v : output) err w after :=
    match v with
    | NullView => after = w
    | TextView x p bytes => exists mid,
        (match release_slot access w x with
         | None => mid = w
         | Some k => text_hook m k x p bytes err w mid
         end) /\ release_owner access x err mid after
    | Exported i => release access i err w after
    end.

  Definition buffers := Units (arguments s) spelling convert (λ _ v e, release_view v (Some e)).

  Lemma read_result x w out after :
    convert ReadBuffer x w out after <->
    exists r, acquire access x 0 w r after /\
      out = match r with
            | Returned i => Returned (Exported i,true)
            | Raised e => Raised (None,e) end.
  Proof.
    split.
    - intros ([[|x' p d|i]|e] & -> & H); try done.
      + by exists (Returned i).
      + by exists (Raised e).
    - intros ([i|e] & H & ->); [by exists (Returned (Exported i))|by exists (Raised e)].
  Qed.

  Lemma write_failure x w partial e after :
    convert WriteBuffer x w (Raised (partial,e)) after <->
    partial = None /\ exists prior failed ready,
      acquire access x 1 w (Raised prior) failed /\
      clear_error m prior failed ready /\ need_writable m x ready e after.
  Proof.
    split.
    - intros ([v|err] & He & H); first discriminate. injection He as -> ->. done.
    - intros [-> H]. by exists (Raised e).
  Qed.

  Lemma write_success x w v b after :
    convert WriteBuffer x w (Returned (v,b)) after <->
    exists i, v = Exported i /\ b = true /\ acquire access x 1 w (Returned i) after /\
      readonly (contents i) = false.
  Proof.
    split.
    - intros ([y|err] & He & H); last discriminate. injection He as -> ->.
      destruct y as [|x' p d|i]; try done.
      exists i. split; first done. split; first done. split; first done.
      apply (proj1 (proj2 (proj2 (proj2 H)))). done.
    - intros (i & -> & -> & H & _). by exists (Returned (Exported i)).
  Qed.

  Lemma none_view x w out after :
    is_none s x = true ->
    convert OptionalBuffer x w out after <->
    out = Returned (NullView,true) /\ after = w.
  Proof.
    intros Hx. rewrite /convert /route Hx. split.
    - by intros (r & -> & -> & ->).
    - intros [-> ->]. by exists (Returned NullView).
  Qed.

  Lemma text_ready a x w out after p bytes u :
    route m a x w = FillUTF8 ->
    payload (strings (codecs (views s))) w x = Some u ->
    utf8_cache (strings (codecs (views s))) w x = Some bytes ->
    location (views s) UTF8View w x = Some p ->
    convert a x w out after <->
    out = Returned (TextView x p bytes,true) /\ after = w.
  Proof.
    intros Hr Hx Hcache Hp. rewrite /convert Hr /obtain /chain /utf8_view Hx Hcache.
    split.
    - intros (r & -> & result & ready & (q & Hq & -> & ->) & -> & ->).
      by replace q with p by congruence.
    - intros [-> ->]. exists (Returned (TextView x p bytes)).
      split; first done. exists (Returned (p,bytes)),w. split; last done. by exists p.
  Qed.

  Lemma release_text x p bytes err w after :
    release_slot access w x = None ->
    release_view (TextView x p bytes) err w after <-> release_owner access x err w after.
  Proof. intros H. rewrite /release_view H. split; [by intros (? & -> & Hrel)|by exists w]. Qed.

  (* A client that reads the byte count before releasing a y* view
     has exactly the existing get-buffer / length / release behavior. *)
  Definition parse_length x : effect W Z E :=
    chain (obtain (Request false) x) (λ v,
      cleanup release_view v (succeed
        (match v with Exported i => export_length (registration i) | _ => 0 end))).

  Lemma length_equiv x w out after :
    parse_length x w out after <-> size_during_export access x w out after.
  Proof.
    rewrite /parse_length. destruct out as [n|e].
    - rewrite chain_returned size_success. split.
      + intros ([|x' p d|i] & mid & Hget & Hrest); try done.
        destruct Hrest as (ready & [[= ->] ->] & Hdrop). by exists i,mid.
      + intros (i & mid & Hget & -> & Hdrop). exists (Exported i),mid.
        split; first done. by exists mid.
    - rewrite chain_raised size_failure. split; last by left.
      intros [H|(? & ? & _ & ? & [H _] & _)]; [done|discriminate].
  Qed.
End Views.
