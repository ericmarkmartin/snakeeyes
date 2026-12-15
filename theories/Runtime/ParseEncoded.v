From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs ParseArgs ParseUnits.
Local Open Scope Z_scope.

Inductive policy := TextOnly | AllowBytes.
(* The count supplied with a non-null buffer is its capacity, including
   room for the final NUL. A null buffer selects a fresh allocation. *)
Inductive storage := Terminated | Allocate | Supplied (capacity : nat).
Record format := Format {
  accepts : policy;
  encoding : option text;
  target : storage
}.

Definition spelling a : text :=
  [101;match accepts a with TextOnly => 115 | AllowBytes => 116 end] ++
    match target a with Terminated => [] | _ => [35] end.
Definition counted mode := match mode with Terminated => false | _ => true end.
Definition fresh mode := match mode with Supplied _ => false | _ => true end.

Inductive issue := WrongInput (which : policy) | EmbeddedZero
                 | NoRoom (required : Z) (capacity : nat) | NoMemory.
Inductive plan := Reject (why : issue) | CopyInPlace | CopyFresh.
Inductive write := Placed (data : text) | Cleared.
Definition needed data := character_count data + 1.
Definition decide_copy mode data :=
  match mode with
  | Terminated => if existsb (Z.eqb 0) data then Reject EmbeddedZero else CopyFresh
  | Allocate => CopyFresh
  | Supplied n => if needed data <=? Z.of_nat n then CopyInPlace else Reject (NoRoom (needed data) n)
  end.

Lemma in_place_iff mode data :
  decide_copy mode data = CopyInPlace <->
  exists cap, mode = Supplied cap /\ (length data < cap)%nat.
Proof.
  destruct mode as [| |n]; simpl.
  - destruct (existsb _ _); split; try discriminate; intros (? & ? & _); discriminate.
  - split; [discriminate|intros (? & ? & _); discriminate].
  - rewrite /needed /character_count. destruct (Z.leb_spec (Z.of_nat (length data) + 1) (Z.of_nat n)).
    + split; last done. intros _. exists n. split; [done|lia].
    + split; first discriminate. intros (cap & [= ->] & Hlt). lia.
Qed.

Lemma fresh_iff mode data :
  decide_copy mode data = CopyFresh <->
  mode = Allocate \/ (mode = Terminated /\ existsb (Z.eqb 0) data = false).
Proof.
  destruct mode; simpl.
  - destruct (existsb _ _); intuition congruence.
  - intuition.
  - destruct (_ <=? _); intuition congruence.
Qed.

Definition successful {E} mode data : unit_result write E :=
  Returned (Placed data,fresh mode).
Definition failed {E} partial (e : E) : unit_result write E := Raised (partial,e).

(* The encoder argument is ignored on the two raw et paths, including
   when no such codec exists. A named codec can execute Python code. *)
Inductive source := Raw (bytes : text) | Unicode (chars : text) | Invalid.
Record encoding_model (W O E : Type) := Encoding {
  arguments : parser W O E;
  codecs : codec_model W O E;
  limit : Z;
  allocation : W -> Z -> bool -> Prop;
  release : O -> W -> W -> Prop;
  raise : issue -> O -> W -> E -> W -> Prop
}.
Arguments Encoding {W O E} _ _ _ _ _ _.
Arguments arguments {W O E} _.
Arguments codecs {W O E} _.
Arguments limit {W O E} _.
Arguments allocation {W O E} _.
Arguments release {W O E} _.
Arguments raise {W O E} _.

Inductive transfer :=
  | Done
  | Error (partial : option write) (reason : issue).

Definition written data t :=
  match t with
  | Done => Stored (Placed data)
  | Error partial _ => initial (FailedAt partial)
  end.

Section Encoded.
  Context {W O E : Type}.
  Variable m : encoding_model W O E.
  Local Notation cm := (codecs m).
  Local Notation result := (unit_result write E).

  Definition route a x w :=
    let unicode := match payload (strings cm) w x with
                   | Some s => Unicode s | None => Invalid end in
    match accepts a with
    | TextOnly => unicode
    | AllowBytes =>
        match buffer cm Bytes w x with
        | Some data => Raw data
        | None => match buffer cm ByteArray w x with
                  | Some data => Raw data | None => unicode end
        end
    end.

  Definition load a x path : effect W (O * text) E :=
    match path with
    | Raw data => succeed (x,data)
    | Invalid => reject (raise m (WrongInput (accepts a)) x)
    | Unicode s => λ w out after,
        match out with
        | Raised e => encode cm (Named (encoding a)) None x s w (Raised e) after
        | Returned (tmp,bytes) =>
            encode cm (Named (encoding a)) None x s w (Returned tmp) after /\
            buffer cm Bytes after tmp = Some bytes
        end
    end.

  (* The pinned code evaluates signed size+1. Model valid temporaries
     including the bound on that expression. *)
  Definition prepare a x : effect W (O * text) E :=
    λ w out after, load a x (route a x w) w out after /\
      match out with
      | Raised _ => True
      | Returned (_,data) => needed data <= limit m
      end.

  Definition report x why partial w (out : result) after :=
    exists e, out = failed partial e /\ raise m why x w e after.

  (* The success writes and any failed allocation's NULL store happen
     before the temporary is released. A diagnostic is installed only
     after that release. The allocator runs separately from the Python
     state, as in the Memory contract. *)
  Definition copied mode data (w : W) (out : result) after :=
    out = successful mode data /\ after = w.

  Definition finish mode x tmp data w (out : result) after :=
    exists ready, release m tmp w ready /\
      match decide_copy mode data with
      | Reject why => report x why None ready out after
      | CopyInPlace => copied mode data ready out after
      | CopyFresh => exists ok, allocation m w (needed data) ok /\
          if ok then copied mode data ready out after
          else report x NoMemory (Some Cleared) ready out after
      end.

  Definition store mode data w t :=
    match decide_copy mode data with
    | Reject why => t = Error None why
    | CopyInPlace => t = Done
    | CopyFresh => exists ok, allocation m w (needed data) ok /\
        t = if ok then Done else Error (Some Cleared) NoMemory
    end.

  Definition answer mode x data t :=
    match t with
    | Done => copied mode data
    | Error partial why => report x why partial
    end.

  Lemma finish_order mode x tmp data w out after :
    finish mode x tmp data w out after <->
    exists t ready, store mode data w t /\ release m tmp w ready /\
      answer mode x data t ready out after.
  Proof.
    rewrite /finish /store. destruct (decide_copy _ _) as [why| |]; split.
    - intros (ready & Hdrop & H). by exists (Error None why),ready.
    - intros (? & ready & -> & Hdrop & H). by exists ready.
    - intros (ready & Hdrop & H). by exists Done,ready.
    - intros (? & ready & -> & Hdrop & H). by exists ready.
    - intros (ready & Hdrop & [] & Ha & H).
      + exists Done,ready. split; [by exists true|done].
      + exists (Error (Some Cleared) NoMemory),ready. split; [by exists false|done].
    - intros (t & ready & ([] & Ha & ->) & Hdrop & H); exists ready; split; try exact Hdrop.
      + by exists true.
      + by exists false.
  Qed.

  Definition convert a x w (out : result) after :=
    exists r mid, prepare a x w r mid /\
      match r with
      | Raised e => out = failed None e /\ after = mid
      | Returned (tmp,data) => finish (target a) x tmp data mid out after
      end.

  (* Reclaim consumes the allocation and nulls the output pointer.
     Both are caller storage effects. Neither changes the Python heap. *)
  Definition encoded :=
    Units (arguments m) spelling convert (λ a y _ w after,
      fresh (target a) = true /\ (exists data, y = Placed data) /\ after = w).

  Lemma in_place x tmp data cap w out after :
    (length data < cap)%nat ->
    finish (Supplied cap) x tmp data w out after <->
    out = Returned (Placed data,false) /\ release m tmp w after.
  Proof.
    intros Hfit. have H := proj2 (in_place_iff (Supplied cap) data)
      (ex_intro _ cap (conj eq_refl Hfit)).
    rewrite /finish H /copied. split; [by intros (? & Hdrop & -> & ->)|].
    intros [-> Hdrop]. by exists after.
  Qed.

  Lemma too_small x tmp data cap w out after :
    (cap <= length data)%nat ->
    finish (Supplied cap) x tmp data w out after <->
    exists ready, release m tmp w ready /\
      report x (NoRoom (needed data) cap) None ready out after.
  Proof.
    intros Hshort. rewrite /finish /=. have H : (needed data <=? Z.of_nat cap) = false.
    { apply Z.leb_gt. rewrite /needed /character_count. lia. }
    by rewrite H.
  Qed.

  Lemma raw_input a x w data :
    route a x w = Raw data ->
    forall out after, convert a x w out after <->
      needed data <= limit m /\ finish (target a) x x data w out after.
  Proof.
    intros Hpath out after. rewrite /convert /prepare Hpath /load /succeed. split.
    - by intros (r & mid & [[-> ->] Hbound] & H).
    - intros [Hb H]. by exists (Returned (x,data)),w.
  Qed.

  Lemma rejected a x w out after :
    route a x w = Invalid ->
    convert a x w out after <-> report x (WrongInput (accepts a)) None w out after.
  Proof.
    intros Hpath. rewrite /convert /prepare Hpath /load /reject. split.
    - intros (r & mid & [(e & -> & Hraise) _] & -> & ->). by exists e.
    - intros (e & -> & Hraise). exists (Raised e),after. split; last done.
      split; last done. by exists e.
  Qed.

  Lemma successful_copy a x w y b after :
    convert a x w (Returned (y,b)) after ->
    exists tmp data mid, y = Placed data /\ b = fresh (target a) /\
      prepare a x w (Returned (tmp,data)) mid /\ release m tmp mid after /\
      match decide_copy (target a) data with
      | Reject _ => False
      | CopyInPlace => True
      | CopyFresh => allocation m mid (needed data) true
      end.
  Proof.
    intros ([[tmp data]|e] & mid & Hprep & Hrun); last by destruct Hrun as [H _].
    destruct Hrun as (ready & Hdrop & Hcopy).
    destruct (decide_copy _ _) as [why| |] eqn:Hplan.
    - destruct Hcopy as (? & H & _). discriminate.
    - destruct Hcopy as [[= -> ->] ->]. exists tmp,data,mid. by rewrite Hplan.
    - destruct Hcopy as ([] & Ha & Hcopy); last by destruct Hcopy as (? & H & _).
      destruct Hcopy as [[= -> ->] ->]. exists tmp,data,mid. by rewrite Hplan.
  Qed.

  Lemma failed_copy a x w y e after :
    convert a x w (Raised (y,e)) after ->
    y = None \/ (y = Some Cleared /\ fresh (target a) = true /\
      exists tmp data mid ready,
        prepare a x w (Returned (tmp,data)) mid /\
        decide_copy (target a) data = CopyFresh /\
        allocation m mid (needed data) false /\ release m tmp mid ready /\
        raise m NoMemory x ready e after).
  Proof.
    intros ([[tmp data]|err] & mid & Hprep & Hrun); last by destruct Hrun as [[= -> _] _]; left.
    destruct Hrun as (ready & Hdrop & Hcopy).
    destruct (decide_copy _ _) as [why| |] eqn:Hplan.
    - by destruct Hcopy as (? & [= -> _] & _); left.
    - destruct Hcopy as [H _]. discriminate.
    - destruct Hcopy as ([] & Ha & Hcopy); first by destruct Hcopy as [H _].
      destruct Hcopy as (? & [= -> ->] & Hraise).
      right. split; first done. split.
      + apply fresh_iff in Hplan as [->|[-> _]]; done.
      + by exists tmp,data,mid,ready.
  Qed.
End Encoded.
