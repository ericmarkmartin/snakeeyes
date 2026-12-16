From Stdlib Require Import List ZArith Bool Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Floating DoubleText
  DoubleConversion LongInput FloatWords FloatToken FloatInput FloatText BufferKeep
  FloatBuffer BufferScene BufferProxy FloatScene.

Local Notation answer := (api_result nat nat).
Local Notation position := (api_result atom nat * nat)%type.

(* The decision to accept a token uses the same prefix scan as the
   public parser. This spelling service allocates no backend scratch. *)
Definition read data w : position * scene :=
  let t := scan_input data in
  let n := consumed t in
  match value backend (form t) (firstn n data) with
  | Some d => ((Returned d,n),w)
  | None => ((Raised syntax_error,n),emit w BadLiteral)
  end.

Lemma read_known data w out pos after :
  DoubleConversion.parse backend true None data w out pos after <->
  (out,pos) = (read data w).1 /\ after = (read data w).2.
Proof.
  rewrite /DoubleConversion.parse /convert /read.
  destruct (scan_input data) as [[| |neg|neg] n].
  all: cbn [form consumed orb backend value classify infinity nan rounded report failed succeed reject
    fst snd].
  - split.
    + intros [[H _]|[-> (e & -> & -> & ->)]]; done.
    + intros [[= -> ->] ->]. right. split; first done. by exists syntax_error.
  - split.
    + intros [[_ [_ [e [_ H]]]]|[-> [-> ->]]]; done.
    + intros [[= -> ->] ->]. by right.
  - split; [intros [[H _]|[-> [-> ->]]]; done|intros [[= -> ->] ->]; by right].
  - split; [intros [[H _]|[-> [-> ->]]]; done|intros [[= -> ->] ->]; by right].
Qed.

Definition report x old w : answer * scene :=
  (Raised (render_error (policy w)),rendered x old w).

Lemma render_known R x old w :
  effect_at (reject (A:=nat) (invalid (reader R) x old))
    w (report x old w).1 (report x old w).2.
Proof.
  intros out after. split.
  - by intros (e & -> & -> & ->).
  - intros [-> ->]. by exists (render_error (policy w)).
Qed.

Definition dispatch x expected (a : position) w :=
  if Nat.eqb a.2 expected then
    match a.1 with
    | Returned d => box_value d w
    | Raised e => (Raised e,w)
    end
  else report x (pending a.1) w.

Lemma dispatch_known R x expected answer pos w :
  let r := dispatch x expected (answer,pos) w in
  effect_at (FloatInput.finish (reader R) x expected answer pos) w r.1 r.2.
Proof.
  rewrite /dispatch /FloatInput.finish. cbn [snd fst].
  destruct (Nat.eqb pos expected); last apply render_known.
  destruct answer as [d|e]; [apply box_known|by intros out after].
Qed.

Definition parse_reply x data w : answer * scene :=
  if Nat.eqb (length (left_trim data)) 0 then report x None w else
    let r := read (prefix (left_trim data)) w in
    dispatch x (length (core data)) r.1 r.2.

Theorem inner_known R x data w :
  let r := parse_reply x data w in
  effect_at (inner (reader R) x data) w r.1 r.2.
Proof.
  intros r out after. unfold inner, r, parse_reply.
  destruct (Nat.eqb (length (left_trim data)) 0); first apply render_known.
  have Hr := read_known (prefix (left_trim data)) w.
  destruct (read (prefix (left_trim data)) w) as [[answer pos] mid] eqn:He.
  cbn [fst snd] in *.
  rewrite -(dispatch_known R x (length (core data)) answer pos mid out after).
  split.
  - intros (first & n & ready & Hp & H). by apply Hr in Hp as [[= -> ->] ->].
  - intros H. exists answer,pos,mid. split; last done. by apply Hr.
Qed.

Corollary unmarked R x data w :
  marked data = false ->
  let r := parse_reply x data w in
  effect_at (float_bytes (reader R) x data) w r.1 r.2.
Proof.
  intros H r. rewrite /float_bytes H. exact (inner_known R x data w).
Qed.

Definition reserved out :=
  match out with Returned y => y = thirty_seven | Raised e => e ∈ constants end.

Lemma diagnosed x err w : reserved (report x err w).1.
Proof. apply render_live. Qed.

Lemma dispatch_reserved x expected a w :
  (match a.1 with Raised e => e ∈ constants | Returned _ => True end) ->
  reserved (dispatch x expected a w).1.
Proof.
  intros H. unfold dispatch. destruct (Nat.eqb _ _); last apply diagnosed.
  destruct a as [[d|e] pos]; last done.
  cbn [fst]. unfold box_value. destruct (boxable d); first done.
  change (allocation_error ∈ constants). unfold constants. set_solver.
Qed.

Lemma inner_reserved R x data w out after :
  inner (reader R) x data w out after -> reserved out.
Proof.
  intros H. apply (inner_known R x data w) in H as [-> _].
  unfold parse_reply. destruct (Nat.eqb _ _); first apply diagnosed.
  apply dispatch_reserved. unfold read. destruct (value _ _ _); first done.
  change (syntax_error ∈ constants). unfold constants. set_solver.
Qed.

Lemma parsed_reserved R x data w out after :
  float_bytes (reader R) x data w out after -> reserved out.
Proof.
  unfold float_bytes. destruct (marked data); last apply (inner_reserved R x data w out after).
  intros (first & ready & [(tmp & ->) ->] & Hnext).
  change (checked (reader R) x data tmp w out after) in Hnext.
  unfold checked in Hnext. destruct (cleaned data) as [bytes|].
  - destruct Hnext as (mid & Hp & _). exact (inner_reserved R x bytes w out mid Hp).
  - destruct Hnext as (mid & _ & e & -> & -> & _). apply render_live.
Qed.

Theorem covered R : FloatText.covered (model R).
Proof.
  intros x w out after. rewrite selected /export_float.
  intros ([i|err] & ready & _ & H).
  - destruct H as ([[tmp data]|e] & copied & Hsample & Hnext).
    + destruct Hnext as (closed & (mid & Hread & _) & _).
      exact (parsed_reserved R x data copied out mid Hread).
    + destruct Hnext as [-> _]. destruct Hsample as (data & _ & Hcopy).
      apply (BufferCallbacks.copy_known data ready) in Hcopy as [He _].
      destruct (BufferCallbacks.duplicate_resources data ready) as [_ [_ Hok]]. rewrite -He in Hok. exact Hok.
  - destruct H as (e & -> & -> & _). change (type_error ∈ constants). unfold constants. set_solver.
Qed.

Definition reply x data w :=
  if marked data then
    match cleaned data with
    | Some bytes => parse_reply x bytes w
    | None => report x None w
    end
  else parse_reply x data w.

(* Existence of a scratch identity suffices for the converse. Its name
   has no effect on the returned value or the visible scene. *)
Lemma worker_known {R : Type} (available : R) x data w :
  let r := reply x data w in
  effect_at (float_bytes (reader R) x data) w r.1 r.2.
Proof.
  unfold float_bytes, reply. destruct (marked data); last apply inner_known.
  intros out after. destruct (cleaned data) as [bytes|] eqn:Hclean.
  - rewrite -(inner_known R x bytes w out after). split.
    + intros (r & ready & [(tmp & ->) ->] & H).
      cbn [fst snd] in H. rewrite /checked Hclean in H.
      by destruct H as (mid & H & ->).
    + intros H. exists (Returned available),w.
      split; first (split; last done; by exists available).
      rewrite /checked Hclean. by exists after.
  - rewrite -(render_known R x None w out after). split.
    + intros (r & ready & [(tmp & ->) ->] & H).
      rewrite /checked Hclean in H. by destruct H as (mid & -> & H).
    + intros H. exists (Returned available),w.
      split; first (split; last done; by exists available).
      rewrite /checked Hclean. by exists w.
Qed.

Example separated w : reply source [48;95;51;55]%Z w = (Returned thirty_seven,emit w Built).
Proof. reflexivity. Qed.

Example trailing w : reply source [48;95]%Z w = report source None w.
Proof. reflexivity. Qed.
