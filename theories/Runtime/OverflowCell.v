From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IntegerWidths IndexedInteger.
Local Open Scope Z_scope.

(* The direction cell can also be reachable from a callback. Each
   relation sees the cell before and after that callback, alongside
   the ordinary effect of the indexed integer model. *)
Record cell_access (W O E : Type) := Access {
  on_index : O -> W -> api_result (O * Z) E -> W -> Z -> Z -> Prop;
  on_release : O -> W -> W -> Z -> Z -> Prop
}.
Arguments Access {W O E} _ _.
Arguments on_index {W O E} _.
Arguments on_release {W O E} _.

Definition transform {W O E} (first last : Z -> Z) : cell_access W O E :=
  Access (λ _ _ _ _ seen left, left = first seen)
         (λ _ _ _ seen left, left = last seen).
Definition isolated {W O E} : cell_access W O E := transform id id.

Definition direction n := (report_overflow long_max n).2.
Definition prepared n incoming :=
  if direction n =? 0 then incoming else direction n.
Definition sign (z : Z) := z = -1 \/ z = 0 \/ z = 1.

Lemma direction_sign n : sign (direction n).
Proof.
  rewrite /direction /report_overflow.
  destruct (n <? - (long_max + 1)), (long_max <? n); simpl; unfold sign; auto.
Qed.

Definition expected {E} (out : api_result Z E) : Z :=
  match out with Returned n => direction n | Raised _ => 0 end.

Lemma prepared_zero n : prepared n 0 = direction n.
Proof. rewrite /prepared. by destruct (Z.eqb_spec (direction n) 0). Qed.

Lemma prepared_fit n incoming :
  in_field true 64 n -> prepared n incoming = incoming.
Proof.
  intros Hfit. change (bounds CheckedSigned long_max n) in Hfit.
  by rewrite /prepared /direction (proj1 (report_fits long_max n) Hfit).
Qed.

Lemma prepared_large n incoming :
  ~ in_field true 64 n -> prepared n incoming = direction n.
Proof.
  intros Hbad. change (~ bounds CheckedSigned long_max n) in Hbad.
  rewrite /prepared /direction /report_overflow.
  destruct (n <? - (long_max + 1)) eqn:Hlo; first done.
  destruct (long_max <? n) eqn:Hhi; first done.
  exfalso. apply Hbad. apply report_fits.
  by rewrite /report_overflow Hlo Hhi.
Qed.

Section Conversion.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable access : cell_access W O E.
  Local Notation ints := (base m).
  Local Notation from_index := (index m).
  Local Notation drop := (release m).
  Implicit Types (x tmp : O) (w mid after : W) (flag n before : Z) (e : E).

  (* Both APIs first initialize the cell to zero. Success that fits has
     no further write. An oversized answer sets the direction before
     the temporary is released. A failed index needs no further work. *)
  Definition convert x w (out : api_result Z E) flag after : Prop :=
    match integer_payload ints w x with
    | Some n => out = Returned n /\ flag = direction n /\ after = w
    | None =>
        match out with
        | Raised e => from_index x w (Raised e) after /\
            on_index access x w (Raised e) after 0 flag
        | Returned n =>
            exists tmp mid before,
              from_index x w (Returned (tmp,n)) mid /\
              on_index access x w (Returned (tmp,n)) mid 0 before /\
              drop tmp None mid after /\
              on_release access tmp mid after (prepared n before) flag
        end
    end.

  Lemma convert_direct x w n out flag after :
    integer_payload ints w x = Some n ->
    convert x w out flag after <-> out = Returned n /\ flag = direction n /\ after = w.
  Proof. intros Hx. by rewrite /convert Hx. Qed.

  (* Removing the output from the observation recovers the ordinary
     effect in all cases, even when callbacks change the cell. *)
  Lemma forget_cell x w out flag after :
    convert x w out flag after -> extract (indexed_model m) CheckedSigned x w out after.
  Proof.
    rewrite /convert /extract /indexed_model /=.
    destruct (integer_payload ints w x) as [n|]; first by intros [-> [_ ->]].
    destruct out as [n|e].
    - intros (tmp & mid & before & Hindex & _ & Hdrop & _).
      apply chain_returned. exists (tmp,n), mid. split; first done. by exists mid.
    - intros [Hindex _]. apply chain_raised. by left.
  Qed.

  Definition safe_output x w :=
    integer_payload ints w x = None ->
    (forall e after flag,
      from_index x w (Raised e) after ->
      on_index access x w (Raised e) after 0 flag -> flag = 0) /\
    (forall tmp n mid before flag after,
      from_index x w (Returned (tmp,n)) mid ->
      on_index access x w (Returned (tmp,n)) mid 0 before ->
      drop tmp None mid after ->
      on_release access tmp mid after (prepared n before) flag -> flag = direction n).

  Theorem safe_iff x w :
    safe_output x w <->
    (forall out flag after, convert x w out flag after -> flag = expected out).
  Proof.
    split.
    - intros H out flag after. rewrite /convert.
      destruct (integer_payload ints w x) as [n|] eqn:Hx; first by intros [-> [-> _]].
      destruct (H Hx) as [Herr Hok]. destruct out as [n|e].
      + intros (tmp & mid & before & Hi & Hfirst & Hd & Hlast).
        exact (Hok tmp n mid before flag after Hi Hfirst Hd Hlast).
      + intros [Hi Hfirst]. exact (Herr e after flag Hi Hfirst).
    - intros H Hx. split.
      + intros e after flag Hi Hfirst. apply (H (Raised e) flag after).
        by rewrite /convert Hx.
      + intros tmp n mid before flag after Hi Hfirst Hd Hlast.
        apply (H (Returned n) flag after). rewrite /convert Hx. by exists tmp, mid, before.
  Qed.
End Conversion.

Section Transforms.
  Context {W O E : Type}.
  Variable m : indexed_integer W O E.
  Local Notation ints := (base m).
  Local Notation get := (extract (indexed_model m) CheckedSigned).
  Implicit Types (x : O) (w after : W) (flag : Z) (out : api_result Z E).

  Definition observed first last x w out :=
    match integer_payload ints w x, out with
    | Some _, _ => expected out
    | None, Raised _ => first 0
    | None, Returned n => last (prepared n (first 0))
    end.

  Lemma transform_exact first last x w out flag after :
    convert m (transform first last) x w out flag after <->
    get x w out after /\ flag = observed first last x w out.
  Proof.
    split.
    - intros H. split; first exact (forget_cell m _ x w out flag after H).
      rewrite /convert in H. rewrite /observed.
      destruct (integer_payload ints w x) as [n|]; first by destruct H as [-> [-> _]].
      destruct out as [n|e]; last by destruct H.
      by destruct H as (tmp & mid & before & _ & -> & _ & ->).
    - rewrite /convert /observed /extract /indexed_model /=.
      destruct (integer_payload ints w x) as [n|]; first by intros [[-> ->] ->].
      destruct out as [n|e].
      + rewrite chain_returned.
        intros [([tmp v] & mid & Hi & u & [[= He] ->] & Hd) ->].
        simpl in He. subst n. by exists tmp, mid, (first 0).
      + rewrite chain_raised.
        intros [[Hi|(r & mid & _ & u & [Hbad _] & _)] ->]; [done|discriminate].
  Qed.

  Theorem isolated_exact x w out flag after :
    convert m isolated x w out flag after <-> get x w out after /\ flag = expected out.
  Proof.
    rewrite /isolated transform_exact /observed.
    destruct (integer_payload ints w x), out; try done. by rewrite /id prepared_zero.
  Qed.

  Corollary safe_isolated x w : safe_output m isolated x w.
  Proof.
    apply safe_iff. intros out flag after. rewrite isolated_exact. by intros [_ ->].
  Qed.

  (* A write during acquisition is always overwritten on the oversized
     branch. A rewrite during release survives on that same branch. *)
  Lemma large_observed first last x w n :
    integer_payload ints w x = None -> ~in_field true 64 n ->
    observed first last x w (Returned n) = last (direction n).
  Proof. intros Hx Hn. by rewrite /observed Hx (prepared_large n _ Hn). Qed.

  Lemma fit_observed first last x w n :
    integer_payload ints w x = None -> in_field true 64 n ->
    observed first last x w (Returned n) = last (first 0).
  Proof. intros Hx Hn. by rewrite /observed Hx (prepared_fit n _ Hn). Qed.
End Transforms.
