From Stdlib Require Import ZArith List Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Integral LongLiteral LongConversion.
Require SnakeEyes.Runtime.FormatStream SnakeEyes.Runtime.RadixRoundTrip.
Import ListNotations.
Local Open Scope Z_scope.

(* A sized input is different from the prefix seen by the raw C parser.
   For Unicode the ASCII reference is a separate root even when it
   contains the very same object as the source. *)
Inductive subject (O : Type) :=
| ByteString (owner : O)
| Transformed (original ascii : O).
Arguments ByteString {O} _.
Arguments Transformed {O} _ _.

Definition source {O} (s : subject O) :=
  match s with ByteString x | Transformed x _ => x end.

Inductive diagnostic (O : Type) :=
| InvalidBytes (prefix : text)
| InvalidText (name : O).
Arguments InvalidBytes {O} _.
Arguments InvalidText {O} _.
Definition describe {O} (s : subject O) data :=
  match s with
  | ByteString _ => InvalidBytes (firstn 200 data)
  | Transformed x _ => InvalidText x
  end.

(* The outer operation can format a different diagnostic, replacing
   an error already installed by PyLong_FromString. Rendering the
   original Unicode object may itself invoke __repr__ and raise. *)
Record input_model (W O E : Type) := InputModel {
  parser : long_model W O E;
  diagnose : diagnostic O -> option E -> W -> E -> W -> Prop
}.
Arguments InputModel {W O E} _ _.
Arguments parser {W O E} _.
Arguments diagnose {W O E} _.

Definition prefix := RadixRoundTrip.prefix.

Lemma prefix_length data :
  (length (prefix data) <= length data)%nat /\
  (length (prefix data) = length data -> prefix data = data /\ ~In 0 data).
Proof.
  induction data as [|c data [Hlen Hall]]; first (simpl; auto).
  cbn [prefix RadixRoundTrip.prefix FormatStream.c_prefix length In].
  destruct (Z.eqb_spec c 0) as [->|Hne].
  - simpl. split; lia.
  - cbn [length]. split; first lia. intros [= H].
    destruct (Hall H) as [Hp Hnone]. split; first by f_equal. tauto.
Qed.

Definition accept {O E} data (first : api_result O E) (written : option nat) :=
  match written,first with
  | None,_ => true
  | Some pos,Returned _ => Nat.eqb pos (length (data : text))
  | Some _,Raised _ => false
  end.

Section Input.
  Context {W O E : Type}.
  Variable m : input_model W O E.
  Local Notation q := (parser m).
  Local Notation drop := (release q).
  Local Notation result := (api_result O E).

  Definition release_ascii s err (w after : W) :=
    match s with ByteString _ => after = w | Transformed _ tmp => drop tmp err w after end.

  Definition on_mismatch subject first : effect W O E :=
    match first with
    | Returned tmp => fun w out after => exists mid,
        drop tmp None w mid /\ reject (diagnose m subject None) mid out after
    | Raised e => reject (diagnose m subject (Some e))
    end.

  Definition check s data first written : effect W O E :=
    if accept data first written then fun w out after => out = first /\ after = w
    else on_mismatch (describe s data) first.

  Definition whole s data : effect W O E :=
    fun w out after => exists first written mid ready,
      from_string q (prefix data) 10 w first mid written /\
      release_ascii s (pending first) mid ready /\
      check s data first written ready out after.

  Lemma mismatch_raised subject first w out after :
    on_mismatch subject first w out after -> exists e, out = Raised e.
  Proof.
    destruct first.
    - intros (mid & _ & e & -> & _). by exists e.
    - intros (e & -> & _). by exists e.
  Qed.

  Lemma whole_returned s data w y after :
    whole s data w (Returned y) after <->
    ~In 0 data /\ exists mid,
      from_string q data 10 w (Returned y) mid (Some (length data)) /\
      release_ascii s None mid after.
  Proof.
    split.
    - intros (first & written & mid & ready & Hparse & Hd & Hcheck).
      unfold check in Hcheck. destruct (accept data first written) eqn:Ha.
      + destruct Hcheck as [<- ->]. destruct (parsed_integer _ _ _ _ _ _ _ Hparse) as [-> _].
        apply Nat.eqb_eq in Ha. destruct (proj2 (prefix_length data) Ha) as [Hp Hnone].
        split; first done. exists mid. by rewrite Hp in Hparse.
      + destruct (mismatch_raised _ _ _ _ _ Hcheck) as [e Hbad]. discriminate.
    - intros [Hnone (mid & Hparse & Hd)]. exists (Returned y), (Some (length data)), mid, after.
      rewrite /prefix (RadixRoundTrip.prefix_full data Hnone). split; first done. split; first done.
      by rewrite /check /accept Nat.eqb_refl.
  Qed.

  Corollary no_truncation s data w out after :
    In 0 data -> whole s data w out after -> exists e, out = Raised e.
  Proof.
    intros Hz H. destruct out as [y|e]; last by exists e.
    apply whole_returned in H as [Hnone _]. contradiction.
  Qed.

  (* The first error passes straight through when no end position
     was written. A written syntax error is diagnosed again. A
     successful temporary from a proper prefix is dropped first. *)
  Lemma whole_raised s data w e after :
    whole s data w (Raised e) after <->
      (exists mid, from_string q (prefix data) 10 w (Raised e) mid None /\
        release_ascii s (Some e) mid after) \/
      (exists old pos mid ready,
        from_string q (prefix data) 10 w (Raised old) mid (Some pos) /\
        release_ascii s (Some old) mid ready /\ diagnose m (describe s data) (Some old) ready e after) \/
      exists tmp mid ready last,
        from_string q (prefix data) 10 w (Returned tmp) mid (Some (length (prefix data))) /\
        length (prefix data) <> length data /\ release_ascii s None mid ready /\
        drop tmp None ready last /\ diagnose m (describe s data) None last e after.
  Proof.
    split.
    - intros ([tmp|old] & written & mid & ready & Hp & Hd & Hcheck).
      + destruct (parsed_integer _ _ _ _ _ _ _ Hp) as [-> _].
        rewrite /check /accept in Hcheck. destruct (Nat.eqb_spec (length (prefix data))
          (length data)) as [He|Hne]; first by destruct Hcheck as [Hbad _].
        destruct Hcheck as (last & Hrelease & err & [= <-] & Hreport).
        right. right. by exists tmp,mid,ready,last.
      + destruct written as [pos|].
        * destruct Hcheck as (err & [= <-] & Hreport). right. left. by exists old,pos,mid,ready.
        * destruct Hcheck as [[= ->] ->]. left. by exists mid.
    - intros [(mid & Hparse & Hd)|[(old & pos & mid & ready & Hparse & Hd & Hreport)|
        (tmp & mid & ready & last & Hparse & Hne & Hd & Hrelease & Hreport)]].
      + by exists (Raised e),None,mid,after.
      + exists (Raised old),(Some pos),mid,ready. split; first done. split; first done.
        by exists e.
      + exists (Returned tmp),(Some (length (prefix data))),mid,ready.
        split; first done. split; first done. rewrite /check /accept (proj2 (Nat.eqb_neq _ _) Hne).
        exists last. split; first done. by exists e.
  Qed.
End Input.
