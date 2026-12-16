From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheStatus.

Section Confirmation.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation result := (api_result (option O) E).
  Local Notation release := (release_value (module_ops m)).
  Variable name old : O.

  Definition read_again :=
    chain (ensure_initialized m name old) (λ _, find m name).

  (* Finalize the first strong reference according to the second
     observation. Both possible causes of failure share one unwind. *)
  Definition finish (seen : result) (w : W) (answer : result) after :=
    match seen with
    | Returned checked => retirement m old checked w answer after
    | Raised e => answer = Raised e ∧
        ∃ mid, release old (Some e) w mid ∧ trim m e mid after
    end.

  Theorem finish_exact w answer after :
    confirm m name old w answer after <->
    ∃ seen at_read, read_again w seen at_read ∧ finish seen at_read answer after.
  Proof.
    destruct answer as [entry|e].
    - rewrite confirmed. split.
      + intros (ready & checked & observed & Hinit & Hread & Hdrop).
        exists (Returned checked),observed. split; last done.
        apply chain_returned. by exists tt,ready.
      + intros ([checked|e] & observed & Hfirst & Hrest); last by destruct Hrest.
        apply chain_returned in Hfirst as ([] & ready & Hinit & Hread).
        by exists ready,checked,observed.
    - rewrite confirmation_error. split.
      + intros (fault & released & Hfail & Hdrop & Htrim).
        exists (Raised e),fault. split.
        * apply chain_raised. destruct Hfail as [H|(ready & Hinit & Hread)]; first by left.
          right. by exists tt,ready.
        * split; first done. by exists released.
      + intros ([checked|err] & fault & Hread & Hrest).
        * exfalso. apply (recheck_no_error m old checked fault e after).
          by apply recheck_exact.
        * destruct Hrest as [He (released & Hdrop & Htrim)]. injection He as ->.
          exists fault,released. split; last done.
          apply chain_raised in Hread as [H|([] & ready & Hinit & Hread)]; first by left.
          right. by exists ready.
  Qed.
End Confirmation.
