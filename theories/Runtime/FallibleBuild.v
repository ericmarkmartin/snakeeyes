From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Indexed Construction Result.
Import ListNotations.

Local Open Scope Z_scope.

Section Build.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable reclaim : array_kind -> O -> Z -> W -> W -> Prop.
  Variable finish : O -> W -> api_result unit E -> W -> Prop.
  Variable kind : array_kind.
  Variable items : list O.
  Local Notation n := (Z.of_nat (length items)).

  (* A failed finish leaves a vacant builder to be released in its new
     world. No release is due when creation itself failed. A successful
     finish publishes precisely the identity returned by creation. *)
  Definition fallible_build w (out : api_result O E) after :=
    exists created mid, create model kind n w created mid /\
    match created with
    | Raised e => out = Raised e /\ after = mid
    | Returned x =>
        exists result last, finish x mid result last /\
        match result with
        | Raised e => out = Raised e /\ reclaim kind x n last after
        | Returned tt => out = Returned x /\ after = last /\
            contents (arrays model) kind last x = Some items
        end
    end.

  Lemma build_returned w x after :
    fallible_build w (Returned x) after <->
    exists mid, create model kind n w (Returned x) mid /\
      finish x mid (Returned tt) after /\ contents (arrays model) kind after x = Some items.
  Proof.
    split.
    - intros ([y|e] & mid & Hcreate & H); [|destruct H; discriminate].
      destruct H as ([[]|e] & last & Hfinish & Heq & Hrest); [|discriminate].
      destruct Hrest as [-> Hcontents]. injection Heq as ->. exists mid. auto.
    - intros (mid & Hcreate & Hfinish & Hcontents).
      exists (Returned x), mid. split; [assumption|]. exists (Returned tt), after. auto.
  Qed.

  Lemma build_raised w e after :
    fallible_build w (Raised e) after <->
    create model kind n w (Raised e) after \/
    exists x mid last, create model kind n w (Returned x) mid /\
      finish x mid (Raised e) last /\ reclaim kind x n last after.
  Proof.
    split.
    - intros ([x|err] & mid & Hcreate & H).
      + destruct H as ([[]|err] & last & Hfinish & Heq & Hrest); [discriminate|].
        injection Heq as ->. right. exists x, mid, last. auto.
      + destruct H as [Heq ->]. injection Heq as ->. auto.
    - intros [Hcreate|(x & mid & last & Hcreate & Hfinish & Hreclaim)].
      + exists (Raised e), after. auto.
      + exists (Returned x), mid. split; [assumption|]. exists (Raised e), last. auto.
  Qed.
End Build.
