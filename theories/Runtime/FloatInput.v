From Stdlib Require Import List ZArith Bool Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Floating DoubleConversion
  LongInput FloatWords FloatToken.
Import ListNotations.

(* [scratch] reserves the underscore-removal buffer, whose size includes
   the terminator. The diagnostic receives the original object and any
   exception installed by the lower-level parser before rendering %R. *)
Record scalar_input (W O E D R : Type) := ScalarInput {
  numbers : conversion W O E D;
  scratch : nat -> effect W R E;
  free : R -> option E -> W -> W -> Prop;
  invalid : O -> option E -> W -> E -> W -> Prop
}.
Arguments ScalarInput {W O E D R} _ _ _ _.
Arguments numbers {W O E D R} _.
Arguments scratch {W O E D R} _.
Arguments free {W O E D R} _.
Arguments invalid {W O E D R} _.

Section Scalar.
  Context {W O E D R : Type}.
  Variable m : scalar_input W O E D R.
  Local Notation q := (numbers m).
  Local Notation box := (build (floats q)).
  Local Notation backend := (DoubleConversion.parse q true None).

  Definition finish x expected (first : api_result D E) pos : effect W O E :=
    if Nat.eqb pos expected then
      match first with
      | Returned d => box (BoxFloat d)
      | Raised e => fun w out after => out = Raised e /\ after = w
      end
    else reject (invalid m x (pending first)).

  Definition inner x data : effect W O E :=
    if Nat.eqb (length (left_trim data)) 0 then reject (invalid m x None)
    else fun w out after => exists first pos mid,
      backend (prefix (left_trim data)) w first pos mid /\
      finish x (length (core data)) first pos mid out after.

  (* For a misplaced underscore the scratch area is freed before
     rendering the error. Otherwise it outlives the whole inner call. *)
  Definition checked x data tmp : effect W O E :=
    match cleaned data with
    | Some bytes => cleanup (free m) tmp (inner x bytes)
    | None => fun w out after => exists mid,
        free m tmp None w mid /\ reject (invalid m x None) mid out after
    end.

  Definition float_bytes x data : effect W O E :=
    if marked data then chain (scratch m (S (length data))) (checked x data)
    else inner x data.

  Lemma inner_returned x data w y after :
    inner x data w (Returned y) after <->
    exists d, recognized q data d /\ box (BoxFloat d) w (Returned y) after.
  Proof.
    unfold inner. destruct (Nat.eqb_spec (length (left_trim data)) 0) as [Hz|Hnz].
    - split; first by intros (e & H & _).
      intros (d & [_ [Hne _]] & _). apply length_zero_iff_nil in Hz. contradiction.
    - have Hne : left_trim data <> [] by intros He; rewrite He in Hnz.
      split.
      + intros (first & pos & mid & Hp & Hf). unfold finish in Hf.
        destruct (Nat.eqb_spec pos (length (core data))) as [->|Hpos]; last by destruct Hf as (e & H & _).
        destruct first as [d|e]; last by destruct Hf as [H _].
        apply (token_end q _ _ _ _ Hne) in Hp as [Hr ->]. by exists d.
      + intros (d & Hr & Hb). exists (Returned d),(length (core data)),w.
        rewrite /finish Nat.eqb_refl. split; last done. apply (token_end q _ _ _ _ Hne). done.
  Qed.

  Lemma checked_returned x data tmp w y after :
    checked x data tmp w (Returned y) after <->
    exists d mid, spelling q data d /\ box (BoxFloat d) w (Returned y) mid /\
      free m tmp None mid after.
  Proof.
    unfold checked. destruct (cleaned data) as [bytes|] eqn:Hclean.
    - apply cleaned_iff in Hclean as [Hz [Hok ->]].
      split.
      + intros (mid & Hp & Hd). apply inner_returned in Hp as (d & Hr & Hb).
        exists d,mid. by split.
      + intros (d & mid & [_ Hr] & Hb & Hd). exists mid. split; last done.
        apply inner_returned. by exists d.
    - split; first by intros (mid & _ & e & H & _).
      intros (d & mid & Hs & _). have Hz := recognized_zero _ _ _ Hs.
      have H : cleaned data = Some (strip data).
      { apply cleaned_iff. by destruct Hs as [Hp _]. }
      congruence.
  Qed.

  Definition boxed data d : effect W O E :=
    let action := box (BoxFloat d) in
    if marked data then chain (scratch m (S (length data)))
      (fun tmp => cleanup (free m) tmp action) else action.

  (* The complete lexical specification of a success. Dropping storage
     on the marked path remains observable through the returned world. *)
  Theorem bytes_returned x data w y after :
    float_bytes x data w (Returned y) after <->
    exists d, spelling q data d /\ boxed data d w (Returned y) after.
  Proof.
    rewrite /float_bytes /boxed. destruct (marked data) eqn:Hm.
    - rewrite chain_returned. split.
      + intros (tmp & ready & Hs & Hc).
        apply checked_returned in Hc as (d & mid & Hspell & Hb & Hd).
        exists d. split; first done. apply chain_returned.
        exists tmp,ready. split; first done. by exists mid.
      + intros (d & Hspell & Hc). apply chain_returned in Hc as
          (tmp & ready & Hs & mid & Hb & Hd). exists tmp,ready. split; first done.
        apply checked_returned. by exists d,mid.
    - rewrite inner_returned. split.
      + intros (d & Hr & Hb). destruct (plain_words _ Hm (proj1 Hr)) as [Hp Hs].
        exists d. by rewrite /spelling Hs.
      + intros (d & Hspell & Hb).
        destruct (plain_words _ Hm (recognized_zero _ _ _ Hspell)) as [Hp Hs].
        exists d. by rewrite /spelling Hs in Hspell; destruct Hspell.
  Qed.

  Corollary no_truncation x ascii s w y after :
    float_bytes x (DecimalChars.digits ascii s) w (Returned y) after ->
    ~ In 0%Z s /\ length (DecimalChars.digits ascii s) = length s.
  Proof. rewrite bytes_returned. intros (d & H & _). exact (spelling_complete _ _ _ _ H). Qed.

  (* In prefix mode without an overflow exception the backend only
     fails at position zero. The wrapper must render the original
     object even when this replaces the backend allocation error. *)
  Lemma rewrite_failure x data w old pos ready out after :
    left_trim data <> [] ->
    backend (prefix (left_trim data)) w (Raised old) pos ready ->
    finish x (length (core data)) (Raised old) pos ready out after <->
      reject (invalid m x (Some old)) ready out after.
  Proof.
    intros Hne Hp. destruct (backend_failure _ _ _ _ _ _ Hp) as [-> _].
    have Hnz := nonempty_core _ Hne. destruct (core data); done.
  Qed.

  Lemma inner_raised x data w e after :
    inner x data w (Raised e) after <->
    (left_trim data = [] /\ invalid m x None w e after) \/
    (left_trim data <> [] /\ exists first pos mid,
      backend (prefix (left_trim data)) w first pos mid /\
      pos <> length (core data) /\ invalid m x (pending first) mid e after) \/
    (exists d, recognized q data d /\ box (BoxFloat d) w (Raised e) after).
  Proof.
    unfold inner. destruct (Nat.eqb_spec (length (left_trim data)) 0) as [Hz|Hnz].
    - apply length_zero_iff_nil in Hz. split.
      + intros (err & [= <-] & H). by left.
      + intros [[_ H]|[[H _]|(d & [_ [H _]] & _)]]; try contradiction. by exists e.
    - have Hne : left_trim data <> [] by intros He; rewrite He in Hnz.
      split.
      + intros (first & pos & mid & Hp & Hf). right. unfold finish in Hf.
        destruct (Nat.eqb_spec pos (length (core data))) as [He|Hpos].
        * subst pos. right. destruct first as [d|old].
          -- apply (token_end q _ _ _ _ Hne) in Hp as [Hr ->]. by exists d.
          -- destruct (backend_failure _ _ _ _ _ _ Hp) as [Hz _].
             apply length_zero_iff_nil in Hz. by destruct (nonempty_core _ Hne Hz).
        * destruct Hf as (err & [= <-] & H). left. split; first done.
          by exists first,pos,mid.
      + intros [[H _]|[[_ (first & pos & mid & Hp & Hpos & Hi)]|(d & Hr & Hb)]].
        * contradiction.
        * exists first,pos,mid. split; first done.
          rewrite /finish (proj2 (Nat.eqb_neq _ _) Hpos). by exists e.
        * exists (Returned d),(length (core data)),w. rewrite /finish Nat.eqb_refl.
          split; last done. apply (token_end q _ _ _ _ Hne). done.
  Qed.

  Definition stable := forall tmp y d err w after,
    float_payload (floats q) w y = Some d -> free m tmp err w after ->
    float_payload (floats q) after y = Some d.

  Lemma bytes_payload x data w y after :
    stable -> float_bytes x data w (Returned y) after ->
    exists d, spelling q data d /\ float_payload (floats q) after y = Some d.
  Proof.
    intros Hstable. rewrite bytes_returned. intros (d & Hspell & Hb).
    exists d. split; first done. unfold boxed in Hb. destruct (marked data).
    - apply chain_returned in Hb as (tmp & ready & _ & mid & [_ Hp] & Hd).
      exact (Hstable _ _ _ _ _ _ Hp Hd).
    - exact (proj2 Hb).
  Qed.
End Scalar.
