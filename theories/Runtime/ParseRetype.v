From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Truth ParseArgs ParseUnits ParseSimple
  ParseGuards ParseScalars ParseChoice ParsePrefix.
Local Open Scope Z_scope.

Definition units {O} (cls : O) := [inl Predicate;inr (OfType cls)].

Section Retype.
  Context {W O E : Type}.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Definition model := choice (scalars sm) (guarded gm).
  Local Notation checked := (λ cls w x, passes gm (OfType cls) w x).
  Local Notation output := (answer (Z + W * O) E).
  Local Notation word := (λ b, Stored (inl (truth_int IsTrue b))).

  (* The predicate can change the second object's type. The O! check
     and the address of the resulting borrow both use the later state. *)
  Inductive observed cls x y w : output -> W -> Prop :=
  | Interrupted e after :
      truth sm x w (Raised e) after ->
      observed cls x y w (Answer [Refused;Unchanged] (Raised e)) after
  | Rejected b mid e after :
      truth sm x w (Returned b) mid -> checked cls mid y = false ->
      ParseGuards.mismatch gm (OfType cls) y mid e after ->
      observed cls x y w (Answer [word b;Refused] (Raised e)) after
  | Accepted b after :
      truth sm x w (Returned b) after -> checked cls after y = true ->
      observed cls x y w (Answer [word b;Stored (inr (after,y))] (Returned tt)) after.

  Theorem trace cls x y w r after :
    convert_all model (units cls) [x;y] w r after <-> observed cls x y w r after.
  Proof.
    rewrite (prepend (arguments sm) spelling (convert sm) (guarded gm)
      Predicate [OfType cls] x [y]). split.
    - intros [(e & Hfail & ->)|(n & mid & tail & Htruth & Hguard & ->)].
      + apply truth_exact in Hfail as ([b|err] & Ht & He); first discriminate.
        injection He as ->. by constructor.
      + apply truth_exact in Htruth as ([b|err] & Ht & He); last discriminate.
        injection He as ->. apply convert_one in Hguard as (out & (v & -> & Hg) & ->).
        rewrite /check in Hg. destruct (checked cls mid y) eqn:Htype.
        * destruct Hg as [-> ->]. by eapply Accepted.
        * destruct Hg as (e & -> & Hfail). by eapply Rejected; eauto.
    - intros H. inversion H as [e end' Ht|b mid e end' Ht Htype Hfail|b end' Ht Htype]; subst.
      + left. exists e. split; last done. apply truth_exact. by exists (Raised e).
      + right. exists (truth_int IsTrue b),mid,(single_result (Raised e)).
        split; first by apply truth_exact; exists (Returned b).
        split; last done. apply convert_one. exists (keep (Raised e)). split; last done.
        exists (Raised e). split; first done. rewrite /check Htype. by exists e.
      + right. exists (truth_int IsTrue b),after,(single_result (Returned (after,y))).
        split; first by apply truth_exact; exists (Returned b).
        split; last done. apply convert_one. exists (keep (Returned (after,y))). split; last done.
        exists (Returned (after,y)). split; first done. by rewrite /check Htype.
  Qed.
End Retype.
