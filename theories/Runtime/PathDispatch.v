From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects PathConversion.

(* A release can change both the object graph and subsequent dispatch.
   The lookup result, the bound callable and the path it returns have
   distinct lifetimes. In particular, the call's result is classified
   only once the bound callable has been released. *)
Section Dispatch.
  Context {W O E : Type}.
  Variable m : path_model W O E.

  Definition supported w x :=
    match view m w x with Some _ => true | None => false end.

  Definition check_value (test : W -> O -> bool) why x : effect W O E :=
    λ w, if test w x then succeed x w else reject_and_release m why x w.

  Definition checked_call f :=
    chain (cleanup (release m) f (invoke m f)) (check_value supported InvalidResult).

  Definition dispatch x : effect W O E :=
    λ w out after, ∃ found mid, special m x w found mid /\
      match found with
      | Returned (Some f) => checked_call f mid out after
      | Returned None => reject m MissingMethod None mid out after
      | Raised e => reject m MissingMethod (Some e) mid out after
      end.

  Lemma rejected why x w out after :
    cleanup (release m) x (reject m why None) w out after <->
      reject_and_release m why x w out after.
  Proof.
    split.
    - intros (mid & (e & -> & Hfail) & Hrelease). by exists e,mid.
    - intros (e & mid & -> & Hfail & Hrelease). exists mid. split; last done. by exists e.
  Qed.

  Lemma result_checked x w out after :
    check_value supported InvalidResult x w out after <-> validate m x w out after.
  Proof.
    rewrite /check_value /supported /validate. by destruct (view m w x).
  Qed.

  Lemma called f w out after :
    checked_call f w out after <-> call_method m f w out after.
  Proof.
    split.
    - intros (result & ready & (mid & Hcall & Hrelease) & Hlast).
      exists result,mid,ready. split; first done. split; first done.
      destruct result; last done. by apply result_checked.
    - intros (result & mid & ready & Hcall & Hrelease & Hlast).
      exists result,ready. split; first by exists mid.
      destruct result; last done. by apply result_checked.
  Qed.

  Theorem dispatch_exact x w out after :
    (if supported w x then succeed x w else dispatch x w) out after <->
      resolve m x w out after.
  Proof.
    rewrite /supported /resolve. destruct (view m w x); first done.
    split; intros (found & mid & Hfind & Hrest);
      exists found,mid; split; first done.
    all: destruct found as [[f|]|e]; try done; by apply called.
  Qed.
End Dispatch.
