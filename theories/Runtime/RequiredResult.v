From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects RequiredRead.

(* A caller can turn a nullable API result into the ordinary object
   result protocol by installing an exception on a clear miss. *)
Section Required.
  Context {W O E : Type}.
  Variable probe : effect W (option O) E.
  Variable missing : W -> E -> W -> Prop.

  Lemma hit s x t :
    required probe missing s (Returned x) t ↔ probe s (Returned (Some x)) t.
  Proof.
    rewrite /required chain_returned. split.
    - intros ([y|] & u & Hread & H).
      + destruct H as [[= ->] ->]. done.
      + by destruct H as (e & Hbad & _).
    - intros Hread. by exists (Some x),t.
  Qed.

  Lemma error s e t :
    required probe missing s (Raised e) t ↔
    probe s (Raised e) t ∨ ∃ u,probe s (Returned None) u ∧ missing u e t.
  Proof.
    rewrite /required chain_raised. split; intros [H|H]; try by left.
    - destruct H as ([x|] & u & Hread & H).
      + by destruct H as [Hbad _].
      + destruct H as (e' & [= ->] & Hreport). right. by exists u.
    - destruct H as (u & Hread & Hreport).
      right. exists None,u. split; first done. by exists e.
  Qed.

  Lemma preserve s out t :
    probe s (match out with
      | Returned x => Returned (Some x)
      | Raised e => Raised e
      end) t -> required probe missing s out t.
  Proof. destruct out as [x|e]; [apply hit|intros H;apply error;by left]. Qed.

  Lemma repair s u e t :
    probe s (Returned None) u -> missing u e t ->
    required probe missing s (Raised e) t.
  Proof. intros Hp Hm. apply error. right. by exists u. Qed.

  (* No determinism of the reporter is needed to rule out a change
     in the original success or in an existing exception. *)
  Theorem unchanged s out t :
    (∀ r u,probe s r u -> r = match out with
       | Returned x => Returned (Some x)
       | Raised e => Raised e
       end ∧ u = t) ->
    ∀ r u,required probe missing s r u -> r = out ∧ u = t.
  Proof.
    intros Hknown [x|e] u Hr.
    - apply hit in Hr. apply Hknown in Hr as [Ho ->]. destruct out; split; congruence.
    - apply error in Hr as [He|(v & Hp & _)].
      + apply Hknown in He as [Ho ->]. destruct out; split; congruence.
      + apply Hknown in Hp as [Ho _]. destruct out; discriminate.
  Qed.

  Theorem repaired s u :
    (∀ r t,probe s r t -> r = Returned None ∧ t = u) ->
    ∀ r t,required probe missing s r t -> ∃ e,r = Raised e ∧ missing u e t.
  Proof.
    intros Hknown [x|e] t Hr.
    - apply hit in Hr. by apply Hknown in Hr as [Hbad _].
    - apply error in Hr as [He|(v & Hp & Hm)].
      + by apply Hknown in He as [Hbad _].
      + apply Hknown in Hp as [_ ->]. by exists e.
  Qed.
End Required.
