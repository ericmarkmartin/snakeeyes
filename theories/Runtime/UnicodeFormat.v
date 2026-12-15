From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs WideText Representation Calls
  StringFormat Writer FormatNumber FormatSyntax FormatFields.
Local Open Scope Z_scope.

(* %S, %R and %A use the same method dispatch as the object APIs.
   %T takes a temporary root to the current class. %N requires a
   type object and reports a type error on any other object. *)
Record model (W O P E : Type) := Model {
  display_ops : render_model W O E;
  types : call_model W O E;
  qualified_colon : O -> effect W O E;
  invalid_type : W -> E -> W -> Prop;
  invalid_wide : W -> E -> W -> Prop;
  address : P -> text;
  write : text -> option O -> text -> effect W unit E;
  abort : text -> E -> W -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments Model {W O P E} _ _ _ _ _ _ _ _ _.
Arguments display_ops {W O P E} _.
Arguments types {W O P E} _.
Arguments qualified_colon {W O P E} _.
Arguments invalid_type {W O P E} _.
Arguments invalid_wide {W O P E} _.
Arguments address {W O P E} _.
Arguments write {W O P E} _.
Arguments abort {W O P E} _.
Arguments release {W O P E} _.

Section Format.
  Context {W O P E : Type}.
  Variable m : model W O P E.
  Definition strings := Codecs.strings (codecs (display_ops m)).
  Definition writer := Writer (write m) (Text.build strings) (abort m).
  Local Notation output := (Writer.put writer).
  Local Notation task := (instruction W E).
  Local Notation produce := (effect W O E).
  Local Notation part := (piece O text P).

  Definition qualified (alt : bool) cls : produce :=
    if alt then qualified_colon m cls else field_call (types m) FullyQualified cls.
  Definition display (kind : FormatSyntax.display) (alt : bool) obj : produce :=
    match kind with
    | Repr => render (display_ops m) Representation.Repr (Some obj)
    | Str => render (display_ops m) Representation.Str (Some obj)
    | Ascii => render (display_ops m) Representation.Ascii (Some obj)
    | TypeOf => λ w, let cls := actual_type (types m) w obj in
        cleanup (release m) cls (qualified alt cls) w
    | TypeName => λ w out final,
        (is_type (types m) w obj /\ qualified alt obj w out final) \/
        (¬ is_type (types m) w obj /\ reject (invalid_type m) w out final)
    end.

  Definition decode (kind : encoding) (s : text) : produce :=
    match kind with
    | Narrow => Text.build strings (replace_utf8 s)
    | Wide => if forallb is_codepoint s then Text.build strings s else reject (invalid_wide m)
    end.

  Definition existing (shape : text -> text) obj : task := λ prefix w out final,
    exists raw, string_view strings w obj raw /\ output (Some obj) (shape raw) prefix w out final.

  Definition temporary (make : produce) (shape : text -> text) : task :=
    λ prefix, chain make (λ x, cleanup (release m) x (existing shape x prefix)).

  (* C strings use byte or wchar_t precision before decoding and
     character width after decoding. Python strings use character
     precision. A non-null %V ignores its fallback after reading the
     second pointer from the variadic argument list. *)
  Definition cstring f kind data := temporary (decode kind (clip f data)) (pad f).
  Definition argument f (a : operand O text P) : task :=
    match a with
    | Number _ k n => output None (number f k n)
    | Point n => if is_codepoint n then output None [n]
                 else λ _, Text.failed strings BadOrdinal
    | Address p => output None (address m p)
    | Data kind data => cstring f kind data
    | TextObject obj | Choice _ (Some obj) _ => existing (string f) obj
    | Choice kind None (Some data) => cstring f kind data
    | Choice _ None None => λ _ _ _ _, False
    | Show kind obj => temporary (display kind (alternate (options f)) obj) (string f)
    end.
  Definition step (p : part) : task :=
    match p with
    | Copy s => output None s
    | Escape => output None [37]
    | Field f a => argument f a
    end.

  Definition format (ps : list part) := Writer.format writer (step <$> ps).

  Theorem built ps w x final :
    format ps w (Returned x) final ->
    exists s mid, completed (step <$> ps) [] w s mid /\
      string_view strings final x s.
  Proof.
    intros H. apply Writer.success in H as (s & mid & Hdone & [_ Hstr]).
    by exists s,mid.
  Qed.

  Lemma produced make transform prefix w data final :
    temporary make transform prefix w (Returned data) final <->
    exists x mid raw copied, make w (Returned x) mid /\ string_view strings mid x raw /\
      data = transform raw /\ write m prefix (Some x) data mid (Returned tt) copied /\
      release m x None copied final.
  Proof.
    rewrite /temporary chain_returned. split.
    - intros (x & mid & Hmake & copied & (raw & Hraw & Hwrite) & Hdrop).
      apply known_write in Hwrite as [[[= ->] Hwrite]|(e & H & _)]; last done.
      by exists x,mid,raw,copied.
    - intros (x & mid & raw & copied & Hmake & Hraw & -> & Hwrite & Hdrop).
      exists x,mid. split; first done. exists copied. split; last done.
      exists raw. split; first done. by exists (Returned tt).
  Qed.

  Lemma failed make transform prefix w e final :
    temporary make transform prefix w (Raised e) final <->
    make w (Raised e) final \/
    exists x mid raw copied, make w (Returned x) mid /\ string_view strings mid x raw /\
      write m prefix (Some x) (transform raw) mid (Raised e) copied /\
      release m x (Some e) copied final.
  Proof.
    rewrite /temporary chain_raised. split.
    - intros [H|(x & mid & Hmake & copied & (raw & Hraw & Hwrite) & Hdrop)]; first by left.
      apply known_write in Hwrite as [[H _]|(err & [= ->] & Hwrite)]; first done.
      right. by exists x,mid,raw,copied.
    - intros [H|(x & mid & raw & copied & Hmake & Hraw & Hwrite & Hdrop)]; first by left.
      right. exists x,mid. split; first done. exists copied. split; last done.
      exists raw. split; first done. by exists (Raised e).
  Qed.

  (* A failing conversion short-circuits all later fields. Cleanup
     still runs and can change the world under the new indicator. *)
  Theorem first_error p more w out final :
    (forall data mid, ~ step p [] w (Returned data) mid) ->
    format (p :: more) w out final <->
    exists e mid, out = Raised e /\ step p [] w (Raised e) mid /\ abort m [] e mid final.
  Proof.
    intros Hfail. split.
    - intros ([s|e] & mid & Hjob & H); first by exfalso; eapply Hfail.
      destruct H as [-> H]. by exists e,mid.
    - intros (e & mid & -> & H & Hdrop). by exists (Raised e),mid.
  Qed.

  Lemma unicode_alternative f kind x data :
    argument f (Choice kind (Some x) data) = argument f (TextObject x).
  Proof. done. Qed.

  Lemma wrong_type f x prefix w out final :
    ¬ is_type (types m) w x ->
    argument f (Show TypeName x) prefix w out final <-> reject (invalid_type m) w out final.
  Proof.
    intros Hbad. split.
    - intros (r & mid & [[H _]|[_ (e & -> & H)]] & Hnext); first done.
      destruct Hnext as [-> ->]. by exists e.
    - intros (e & -> & H). exists (Raised e),final. split; last done. right. split; first done.
      by exists e.
  Qed.
End Format.
