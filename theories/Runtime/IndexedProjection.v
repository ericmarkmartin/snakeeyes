From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Conversion
  Integral Methods MethodIndex IndexedInteger BaseLiteral IndexedResult.
Local Open Scope Z_scope.

(* A conversion model can forget the intermediate roots as long as its
   routes include each reachable use of those roots. In particular,
   formatting must include the final release, possibly with an error. *)
Section Projection.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable old : conversion_model W O E.
  Local Notation ints := (base m).
  Implicit Types (x tmp : O) (w mid : W) (b n : Z).

  Definition projects_index x w :=
    match feature old w x ExactInt with
    | true => exists n, effect_at (index m x) w (Returned (x,n)) w /\
        exact_integer ints w x
    | false =>
        (forall out after, public_index m x w out after ->
          convert old AsIndex IndexMethod x w out after) /\
        (forall y after, public_index m x w (Returned y) after ->
          exact_integer ints after y -> feature old after y ExactInt = true)
    end.

  Lemma project_index x w :
    acquired_payload m -> preserves_copy m -> projects_index x w ->
    forall out after, public_index m x w out after ->
      convert_call old AsIndex x w out after.
  Proof.
    intros Ha Hcopy. rewrite /projects_index /convert_call.
    cbn [conversion_path exact_feature].
    destruct (feature old w x ExactInt).
    - intros (n & Hi & He) out after H.
      by apply (exact_answer m x x n w w Hi He) in H.
    - intros [Hroute Hfeature] out after H. split; first by apply Hroute.
      destruct out as [y|e]; last done.
      apply Hfeature; first done. exact (proj1 (index_value_exact m x w y after Ha Hcopy H)).
  Qed.

  Definition projects_base x b w :=
    if bool_decide (valid_base b) then
      (forall e after, index m x w (Raised e) after -> index_value old x w (Raised e) after) /\
      (forall tmp n mid, index m x w (Returned (tmp,n)) mid ->
        index_value old x w (Returned n) mid /\
        forall out after, consume m f b (tmp,n) mid out after ->
          format_integer old b n mid out after) /\
      (forall value after s, string_payload f after value = Some s ->
        unicode_result old after value)
    else forall e after, bad_radix f b w e after -> invalid_base old b w e after.

  Lemma project_base x b w :
    preserves_text m f -> projects_base x b w ->
    forall out after, to_base m f x b w out after -> base_call old x b w out after.
  Proof.
    intros Hstable Hproj out after H. unfold projects_base in Hproj.
    destruct (decide (valid_base b)) as [Hb|Hb].
    - rewrite bool_decide_true in Hproj; first done.
      destruct Hproj as [Hfail [Hok Htext]].
      have Hchain := H. rewrite (valid m f x b Hb) in Hchain.
      destruct Hchain as ([[tmp n]|e] & mid & Hi & Hrest).
      + destruct (Hok _ _ _ Hi) as [Hi' Hfmt].
        apply (Formatted old x b w n mid out after Hb Hi' (Hfmt _ _ Hrest)).
        destruct out as [value|e]; last done.
        destruct (base_value m f x b w value after Hstable H) as
          (_ & _ & _ & _ & s & _ & Hs & _). by apply (Htext value after s).
      + destruct Hrest as [-> ->]. by apply BaseIndexError; last apply Hfail.
    - rewrite bool_decide_false in Hproj; first done.
      rewrite (invalid m f x b Hb) in H. destruct H as (e & -> & Herr).
      by apply BadBase; last apply Hproj.
  Qed.
End Projection.

Lemma projects_integer {W Slot E} `{Countable Id}
    (methods : method_model W Id Slot E) (p : index_protocol W Id E)
    (old : conversion_model W Id E) x w n :
  feature old w x ExactInt = true ->
  integer_payload (numbers p) w x = Some n -> exact_integer (numbers p) w x ->
  projects_index (through_methods methods p) old x w.
Proof.
  intros Hfeature Hpayload Hexact. rewrite /projects_index Hfeature.
  exists n. split; last done. intros out after. by apply integer_index.
Qed.
