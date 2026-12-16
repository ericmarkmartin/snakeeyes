From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Conversion
  Integral Methods MethodIndex IndexedInteger BaseLiteral.
Local Open Scope Z_scope.

(* The optional decimal worker starts above 1000 internal digits in
   the pinned implementation. A different implementation can disable
   it or supply a different boundary. Its behavior can depend on the
   current object, even for two integers with identical payloads. *)
Record formatter (W O E : Type) := Formatter {
  string_payload : W -> O -> option text;
  decimal_bits : option Z;
  trusted_decimal : W -> O -> Z -> Prop;
  render : O -> Z -> Z -> effect W O E;
  bad_radix : Z -> W -> E -> W -> Prop
}.
Arguments Formatter {W O E} _ _ _ _ _.
Arguments string_payload {W O E} _.
Arguments decimal_bits {W O E} _.
Arguments trusted_decimal {W O E} _.
Arguments render {W O E} _.
Arguments bad_radix {W O E} _.

Definition cpython_threshold bits_per_digit := Some (1000 * bits_per_digit).

#[export] Instance radix_valid_dec b : Decision (valid_base b).
Proof. unfold valid_base. apply _. Defined.

Section IndexedResult.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Local Notation ints := (base m).
  Local Notation drop := (release m).
  Local Notation result := (api_result O E).
  Implicit Types (x tmp value : O) (b n : Z) (w mid ready after : W).

  (* The exact case transfers the reference acquired by _PyNumber_Index.
     A subclass needs an exact copy, even on a direct input. *)
  Definition copy_integer tmp n := cleanup drop tmp (construct ints MakeInt n).
  Definition normalize (r : O * Z) : effect W O E :=
    λ w out after,
      (exact_integer ints w r.1 /\ succeed r.1 w out after) \/
      (~exact_integer ints w r.1 /\ copy_integer r.1 r.2 w out after).
  Definition public_index x := chain (index m x) normalize.

  Definition native_digits b n := b <> 10 \/
    match decimal_bits f with
    | None => True
    | Some bits => Z.abs n < 2 ^ bits
    end.
  Definition canonical_at w tmp b n :=
    native_digits b n \/ trusted_decimal f w tmp n.

  (* A Unicode result is unconditional on success. Its contents depend
     on the helper selected in the world left by index acquisition. *)
  Definition format tmp b n : effect W O E :=
    λ w out after, render f tmp b n w out after /\
      match out with
      | Returned y => exists s, string_payload f after y = Some s /\
          (canonical_at w tmp b n -> s = literal b n)
      | Raised _ => True
      end.
  Definition consume b (r : O * Z) := cleanup drop r.1 (format r.1 b r.2).
  Definition to_base x b : effect W O E :=
    if bool_decide (valid_base b) then chain (index m x) (consume b)
    else reject (bad_radix f b).

  Lemma exact_answer x tmp n w mid :
    effect_at (index m x) w (Returned (tmp,n)) mid -> exact_integer ints mid tmp ->
    effect_at (public_index x) w (Returned tmp) mid.
  Proof.
    intros Hi He. eapply chain_success_at; first exact Hi.
    intros out after. split; [intros [[_ H]|[Hbad _]]; [done|contradiction]|by left].
  Qed.

  Lemma subclass_answer x tmp n w mid out ready after :
    effect_at (index m x) w (Returned (tmp,n)) mid ->
    ~exact_integer ints mid tmp ->
    effect_at (construct ints MakeInt n) mid out ready ->
    (forall last, drop tmp (pending out) ready last <-> last = after) ->
    effect_at (public_index x) w out after.
  Proof.
    intros Hi Hsub Hcopy Hd. eapply chain_success_at; first exact Hi.
    intros r last. rewrite -(cleanup_at _ drop tmp _ _ _ _ Hcopy Hd).
    split; [intros [[Hbad _]|[_ H]]; [contradiction|done]|by right].
  Qed.

  Lemma index_raised x w e after :
    public_index x w (Raised e) after <->
    index m x w (Raised e) after \/
    exists tmp n mid ready, index m x w (Returned (tmp,n)) mid /\
      ~exact_integer ints mid tmp /\ build_int ints n mid (Raised e) ready /\
      drop tmp (Some e) ready after.
  Proof.
    rewrite /public_index chain_raised. split; intros [H|H]; try by left.
    - destruct H as ([tmp n] & mid & Hi & [[_ [Hbad _]]|[Hsub [ready [[Hcopy _] Hd]]]]);
        first discriminate.
      right. by exists tmp,n,mid,ready.
    - destruct H as (tmp & n & mid & ready & Hi & Hsub & Hcopy & Hd).
      right. exists (tmp,n),mid. split; first done. right. split; first done.
      exists ready. by auto.
  Qed.

  Definition acquired_payload :=
    forall x tmp n w mid, index m x w (Returned (tmp,n)) mid ->
      integer_payload ints mid tmp = Some n.
  Definition preserves_copy :=
    forall tmp n mid value ready after,
      construct ints MakeInt n mid (Returned value) ready ->
      drop tmp None ready after -> exact_integer ints after value /\
        integer_payload ints after value = Some n.

  Lemma index_value_exact x w value after :
    acquired_payload -> preserves_copy ->
    public_index x w (Returned value) after ->
    exact_integer ints after value /\
    exists tmp n mid, index m x w (Returned (tmp,n)) mid /\
      integer_payload ints after value = Some n.
  Proof.
    intros Hpayload Hstable H. apply chain_returned in H as
      ([tmp n] & mid & Hi & [[Hexact [[= ->] ->]] |[_ [ready [Hcopy Hd]]]]).
    - split; first done. exists tmp,n,mid. split; first done. exact (Hpayload _ _ _ _ _ Hi).
    - destruct (Hstable tmp n mid value ready after Hcopy Hd) as [He Hn].
      split; first done. by exists tmp,n,mid.
  Qed.

  Lemma invalid x b : ~valid_base b -> to_base x b = reject (bad_radix f b).
  Proof. intros Hb. by rewrite /to_base bool_decide_false. Qed.

  Lemma valid x b : valid_base b -> to_base x b = chain (index m x) (consume b).
  Proof. intros Hb. by rewrite /to_base bool_decide_true. Qed.

  Lemma formatted_answer x b tmp n w mid out ready after :
    valid_base b -> effect_at (index m x) w (Returned (tmp,n)) mid ->
    effect_at (format tmp b n) mid out ready ->
    (forall last, drop tmp (pending out) ready last <-> last = after) ->
    effect_at (to_base x b) w out after.
  Proof.
    intros Hb Hi Hformat Hd. rewrite (valid x b Hb).
    eapply chain_success_at; first exact Hi.
    exact (cleanup_at _ drop tmp _ _ _ _ Hformat Hd).
  Qed.

  Lemma base_raised x b w e after :
    valid_base b ->
    to_base x b w (Raised e) after <->
    index m x w (Raised e) after \/
    exists tmp n mid ready, index m x w (Returned (tmp,n)) mid /\
      render f tmp b n mid (Raised e) ready /\ drop tmp (Some e) ready after.
  Proof.
    intros Hb. rewrite (valid x b Hb) chain_raised.
    split; intros [H|H]; try by left.
    - destruct H as ([tmp n] & mid & Hi & ready & [Hformat _] & Hd).
      right. by exists tmp,n,mid,ready.
    - destruct H as (tmp & n & mid & ready & Hi & Hformat & Hd).
      right. exists (tmp,n),mid. split; first done. exists ready. by auto.
  Qed.

  Definition preserves_text :=
    forall tmp b n mid value ready after s,
      format tmp b n mid (Returned value) ready -> string_payload f ready value = Some s ->
      drop tmp None ready after -> string_payload f after value = Some s.

  Lemma base_value x b w value after :
    preserves_text -> to_base x b w (Returned value) after ->
    valid_base b /\
    exists tmp n mid s, index m x w (Returned (tmp,n)) mid /\
      string_payload f after value = Some s /\ (canonical_at mid tmp b n -> s = literal b n).
  Proof.
    intros Hstable H. destruct (decide (valid_base b)) as [Hb|Hb]; last first.
    { rewrite (invalid x b Hb) in H. destruct H as (e & Hbad & _). discriminate. }
    split; first done. rewrite (valid x b Hb) in H.
    apply chain_returned in H as ([tmp n] & mid & Hi & ready & Hformat & Hd).
    destruct (proj2 Hformat) as (s & Hs & Hcanon). exists tmp,n,mid,s.
    split; first done. split; last done. exact (Hstable tmp b n mid value ready after s Hformat Hs Hd).
  Qed.

  Lemma canonical_value x b tmp n w mid value after :
    preserves_text -> effect_at (index m x) w (Returned (tmp,n)) mid ->
    canonical_at mid tmp b n -> to_base x b w (Returned value) after ->
    string_payload f after value = Some (literal b n).
  Proof.
    intros Hstable Hi Htrusted H.
    destruct (base_value x b w value after Hstable H) as
      (_ & obj & z & found & s & Hstep & Hs & Hcanon).
    apply Hi in Hstep as [[= -> ->] ->]. by rewrite (Hcanon Htrusted) in Hs.
  Qed.
End IndexedResult.

Lemma methods_payload {W Slot E} `{Countable Id}
    (methods : method_model W Id Slot E) (p : index_protocol W Id E) :
  acquired_payload (through_methods methods p).
Proof.
  intros x tmp n w mid Hstep.
  exact (method_index_returned methods p x w (tmp,n) mid Hstep).
Qed.
