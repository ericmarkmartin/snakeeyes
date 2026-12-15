From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import base decidable numbers.
From SnakeEyes.Runtime Require Import Result Effects Length.
Local Open Scope Z_scope.

Inductive length_fault := NegativeLength | LengthOverflow.

(* The signed comparison precedes narrowing, even for large negative
   integers that could not be represented by a signed size. *)
Definition classify_length (maximum n : Z) : api_result (length_value maximum) length_fault :=
  match decide (0 <= n) with
  | left Hsign =>
      match decide (n <= maximum) with
      | left Hfits => Returned (make_length n (conj Hsign Hfits))
      | right _ => Raised LengthOverflow
      end
  | right _ => Raised NegativeLength
  end.

Lemma length_negative m n :
  classify_length m n = Raised NegativeLength <-> n < 0.
Proof.
  rewrite /classify_length. destruct (decide (0 <= n)), (decide (n <= m));
    split; intros; try discriminate; try lia; done.
Qed.

Lemma length_overflow m n :
  classify_length m n = Raised LengthOverflow <-> 0 <= n /\ m < n.
Proof.
  rewrite /classify_length. destruct (decide (0 <= n)), (decide (n <= m));
    split; intros; try discriminate; try lia; done.
Qed.

Lemma length_fits m n :
  0 <= n <= m -> exists v, classify_length m n = Returned v /\ length_Z v = n.
Proof.
  rewrite /classify_length. destruct (decide (0 <= n)), (decide (n <= m));
    intros H; try lia. eexists. split; reflexivity.
Qed.

Lemma length_classified m n v :
  classify_length m n = Returned v -> length_Z v = n.
Proof.
  rewrite /classify_length. destruct (decide (0 <= n)), (decide (n <= m));
    try discriminate. by intros [= <-].
Qed.

Section Conversion.
  Context {W Id E : Type}.
  Variable maximum : Z.
  (* A successful index operation returns an owned integer and its
     immutable mathematical value. The original result remains owned.
     When already an integer, the identities may coincide. *)
  Variable index : Id -> effect W (Id * Z) E.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable fault : length_fault -> W -> E -> W -> Prop.

  Definition extract_length value := cleanup release value (index value).

  Definition finish_length (r : Id * Z) : effect W (length_value maximum) E :=
    match classify_length maximum r.2 with
    | Raised NegativeLength => λ w out after, exists ready,
        release r.1 None w ready /\ reject (fault NegativeLength) ready out after
    | Raised LengthOverflow => cleanup release r.1 (reject (fault LengthOverflow))
    | Returned n => cleanup release r.1 (succeed n)
    end.

  Definition convert_length value := chain (extract_length value) finish_length.

  Lemma finish_length_returned obj n w v after :
    finish_length (obj, n) w (Returned v) after <->
      classify_length maximum n = Returned v /\ release obj None w after.
  Proof.
    rewrite /finish_length /=. destruct (classify_length maximum n) as [len|[]].
    - split.
      + intros (mid & [He ->] & Hdrop). injection He as ->. done.
      + intros [[= ->] Hdrop]. by exists w.
    - split; [intros (mid & _ & e & He & _)|intros [He _]]; discriminate.
    - split; [intros (mid & (e & He & _) & _)|intros [He _]]; discriminate.
  Qed.

  Lemma finish_length_raised obj n w e after :
    finish_length (obj, n) w (Raised e) after <->
      (n < 0 /\ exists ready, release obj None w ready /\ fault NegativeLength ready e after) \/
      (0 <= n /\ maximum < n /\ exists ready,
        fault LengthOverflow w e ready /\ release obj (Some e) ready after).
  Proof.
    rewrite /finish_length /=. destruct (classify_length maximum n) as [len|[]] eqn:Hcase.
    - have Hfits : 0 <= n <= maximum.
      { apply length_classified in Hcase. subst n.
        split; [apply length_nonnegative | apply Ssize.ssize_range]. }
      split; [intros (mid & [He _] & _); discriminate|intros [[Hbad _]|[_ [Hbad _]]]; lia].
    - apply length_negative in Hcase. split.
      + intros (mid & Hdrop & err & He & Hfault). injection He as ->.
        left. split; first done. by exists mid.
      + intros [[_ (mid & Hdrop & Hfault)]|[Hbad _]]; last lia.
        exists mid. split; first done. by exists e.
    - apply length_overflow in Hcase as [Hsign Hlarge]. split.
      + intros (mid & (err & He & Hfault) & Hdrop). injection He as ->.
        right. split; first done. split; first done. by exists mid.
      + intros [[Hbad _]|[_ [_ (mid & Hfault & Hdrop)]]]; first lia.
        exists mid. split; last done. by exists e.
  Qed.

  Lemma convert_length_returned value w v after :
    convert_length value w (Returned v) after <->
      exists obj n mid ready, index value w (Returned (obj, n)) mid /\
        release value None mid ready /\ classify_length maximum n = Returned v /\
        release obj None ready after.
  Proof.
    rewrite /convert_length chain_returned /extract_length /cleanup /=. split.
    - intros ([obj n] & ready & (mid & Hindex & Hdrop) & Hfinish).
      apply finish_length_returned in Hfinish as [Hcase Hrelease].
      by exists obj, n, mid, ready.
    - intros (obj & n & mid & ready & Hindex & Hdrop & Hcase & Hrelease).
      exists (obj, n), ready. split; [by exists mid|by apply finish_length_returned].
  Qed.

  Lemma convert_length_raised value w e after :
    convert_length value w (Raised e) after <->
      (exists mid, index value w (Raised e) mid /\ release value (Some e) mid after) \/
      (exists obj n mid ready, index value w (Returned (obj, n)) mid /\
        release value None mid ready /\ finish_length (obj, n) ready (Raised e) after).
  Proof.
    rewrite /convert_length chain_raised /extract_length /cleanup /=. split.
    - intros [Hbad|([obj n] & ready & (mid & Hindex & Hdrop) & Hfinish)]; first by left.
      right. by exists obj, n, mid, ready.
    - intros [Hbad|(obj & n & mid & ready & Hindex & Hdrop & Hfinish)]; first by left.
      right. exists (obj, n), ready. split; [by exists mid|done].
  Qed.

  (* A known index result and known cleanup effects suffice. The
     argument and index need not be distinct and cleanup can mutate. *)
  Lemma known_length_conversion value w obj n mid ready v final :
    (forall out after, index value w out after -> out = Returned (obj, n) /\ after = mid) ->
    (forall after, release value None mid after -> after = ready) ->
    classify_length maximum n = Returned v ->
    (forall after, release obj None ready after -> after = final) ->
    forall out after, convert_length value w out after -> out = Returned v /\ after = final.
  Proof.
    intros Hindex Hvalue Hcase Hobj out after (r & first & (next & Hi & Hd) & Hfinish).
    destruct (Hindex _ _ Hi) as [-> ->]. specialize (Hvalue _ Hd). subst first.
    simpl in Hfinish. rewrite /finish_length /= Hcase in Hfinish.
    destruct Hfinish as (last & [-> ->] & Hdrop). split; first done. by apply Hobj.
  Qed.
End Conversion.
