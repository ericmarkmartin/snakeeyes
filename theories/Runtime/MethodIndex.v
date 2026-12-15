From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Methods Integral LengthConversion.

Definition index_name : list Z := [95; 95; 105; 110; 100; 101; 120; 95; 95]%Z.

(* The integer observations are shared with Runtime.Integral. The
   method-based implementation below supplies invoke_index itself. *)
Record index_protocol (W Id E : Type) := {
  numbers : integral_model W Id E;
  missing_index : Id -> W -> E -> W -> Prop;
  invalid_index : Id -> W -> E -> W -> Prop;
  warn_subclass : Id -> effect W unit E;
  release_index : Id -> option E -> W -> W -> Prop
}.
Arguments numbers {W Id E} _.
Arguments missing_index {W Id E} _.
Arguments invalid_index {W Id E} _.
Arguments warn_subclass {W Id E} _.
Arguments release_index {W Id E} _.

Section Validation.
  Context {W Id E : Type}.
  Variable protocol : index_protocol W Id E.
  Local Notation ints := (numbers protocol).
  Local Notation drop := (release_index protocol).

  (* A strict integer subclass returned by __index__ emits a warning.
     The warning machinery may itself raise. Only a failure consumes
     the temporary here. Success transfers the reference to the caller. *)
  Definition warn_index obj n : effect W (Id * Z) E :=
    λ w out after,
      (out = Returned (obj, n) /\ warn_subclass protocol obj w (Returned tt) after /\
        integer_payload ints after obj = Some n) \/
      exists e mid, out = Raised e /\ warn_subclass protocol obj w (Raised e) mid /\
        drop obj (Some e) mid after.

  Definition validate_index obj : effect W (Id * Z) E :=
    λ w out after, match integer_payload ints w obj with
    | None => cleanup drop obj (reject (invalid_index protocol obj)) w out after
    | Some n => (exact_integer ints w obj /\ succeed (obj, n) w out after) \/
        (~exact_integer ints w obj /\ warn_index obj n w out after)
    end.

  Lemma valid_index obj w r after :
    validate_index obj w (Returned r) after ->
    r.1 = obj /\ integer_payload ints w obj = Some r.2 /\
      integer_payload ints after obj = Some r.2.
  Proof.
    rewrite /validate_index. destruct (integer_payload ints w obj) as [n|] eqn:Hpayload.
    - intros [[_ [He ->]]|[_ [[He [_ Hafter]]|(e & mid & He & _)]]]; try discriminate;
        injection He as ->; done.
    - intros (mid & (e & He & _) & _). discriminate.
  Qed.

  Lemma exact_index obj w n out after :
    integer_payload ints w obj = Some n -> exact_integer ints w obj ->
    validate_index obj w out after <-> out = Returned (obj, n) /\ after = w.
  Proof.
    intros Hpayload Hexact. rewrite /validate_index Hpayload.
    split; [intros [[_ Hgood]|[Hbad _]]; [done|contradiction]|intros Hgood; by left].
  Qed.

  Lemma subclass_index obj w n out after :
    integer_payload ints w obj = Some n -> ~exact_integer ints w obj ->
    validate_index obj w out after <-> warn_index obj n w out after.
  Proof.
    intros Hpayload Hsub. rewrite /validate_index Hpayload.
    split; [intros [[Hbad _]|[_ Hgood]]; [contradiction|done]|intros Hgood; by right].
  Qed.

  Lemma non_integer_index obj w out after :
    integer_payload ints w obj = None -> validate_index obj w out after <->
    exists e mid, out = Raised e /\ invalid_index protocol obj w e mid /\
      drop obj (Some e) mid after.
  Proof.
    intros Hpayload. rewrite /validate_index Hpayload. split.
    - intros (mid & (e & -> & Herr) & Hdrop). by exists e, mid.
    - intros (e & mid & -> & Herr & Hdrop). exists mid. split; last done. by exists e.
  Qed.
End Validation.

Section Methods.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : method_model W Id Slot E.
  Variable protocol : index_protocol W Id E.
  Local Notation ints := (numbers protocol).
  Local Notation drop := (release_index protocol).

  Definition call_index := special_call model index_name (missing_index protocol) [].

  Definition method_index value : effect W (Id * Z) E :=
    λ w, match integer_payload ints w value with
    | Some n => succeed (value, n) w
    | None => chain (call_index value) (validate_index protocol) w
    end.

  (* Even an existing integer subclass bypasses its __index__
     override. This fast path is different from validating a value
     returned by an arbitrary __index__ method. *)
  Lemma integer_index value w n out after :
    integer_payload ints w value = Some n ->
    method_index value w out after <-> out = Returned (value, n) /\ after = w.
  Proof. intros Hpayload. by rewrite /method_index Hpayload. Qed.

  Lemma method_index_returned value w r after :
    method_index value w (Returned r) after -> integer_payload ints after r.1 = Some r.2.
  Proof.
    rewrite /method_index. destruct (integer_payload ints w value) as [n|] eqn:Hpayload.
    - intros [He ->]. by injection He as ->.
    - intros Hstep. apply chain_returned in Hstep as (obj & mid & _ & Hvalid).
      apply valid_index in Hvalid as [Hobj [_ Hafter]]. by rewrite Hobj.
  Qed.

  Lemma method_index_raised value w e after :
    method_index value w (Raised e) after <->
      integer_payload ints w value = None /\
      (call_index value w (Raised e) after \/
       exists obj mid, call_index value w (Returned obj) mid /\
         validate_index protocol obj mid (Raised e) after).
  Proof.
    rewrite /method_index. destruct (integer_payload ints w value) as [n|].
    - split; intros [Hbad _]; discriminate.
    - rewrite chain_raised. split; [intros Hstep|intros [_ Hstep]]; done.
  Qed.

  Definition method_conversion maximum fault :=
    convert_length maximum method_index drop fault.

  (* For primitive integer APIs the converted object is an internal
     temporary. Erasing its identity requires running its cleanup. *)
  Definition index_number value :=
    chain (method_index value) (λ r, cleanup drop r.1 (succeed r.2)).

  Definition method_integers : integral_model W Id E := {|
    integer_payload := integer_payload ints;
    invoke_index := index_number;
    raise_integer := raise_integer ints;
    build_int := build_int ints;
    exact_integer := exact_integer ints;
    boolean := boolean ints
  |}.

  Lemma signed_method_number value w n after :
    integer_payload ints w value = None ->
    extract method_integers CheckedSigned value w (Returned n) after <->
      exists obj mid, method_index value w (Returned (obj, n)) mid /\ drop obj None mid after.
  Proof.
    intros Hpayload. rewrite /extract /= Hpayload /index_number chain_returned. split.
    - intros ([obj z] & mid & Hindex & ready & [He ->] & Hdrop).
      simpl in He. injection He as <-. by exists obj, mid.
    - intros (obj & mid & Hindex & Hdrop).
      exists (obj, n), mid. split; first done. by exists mid.
  Qed.

  Lemma signed_method_raised value w e after :
    integer_payload ints w value = None ->
    extract method_integers CheckedSigned value w (Raised e) after <->
    method_index value w (Raised e) after.
  Proof.
    intros Hpayload. rewrite /extract /= Hpayload /index_number chain_raised.
    split; last by left.
    intros [Hstep|(r & mid & _ & last & [He _] & _)]; [done|discriminate].
  Qed.
End Methods.
