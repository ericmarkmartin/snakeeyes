From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.

(* Turn a designated exception into a successful miss. A successful
   miss that the operation reports directly skips both the exception
   check and the cleanup. Clearing may reenter the runtime. *)
Section Filter.
  Context {W O E : Type}.
  Variable matches : E -> bool.
  Variable clear : E -> W -> W -> Prop.

  Definition filter_result (out : api_result (option O) E) : effect W (option O) E :=
    match out with
    | Returned item => succeed item
    | Raised e => if matches e then fun w final after => final = Returned None /\ clear e w after
      else fun w final after => final = Raised e /\ after = w
    end.

  Definition filter_exception (action : effect W (option O) E) : effect W (option O) E :=
    fun w out after => exists raw mid, action w raw mid /\ filter_result raw mid out after.

  Definition optional_result (action : effect W O E) : effect W (option O) E :=
    chain action (fun item => succeed (Some item)).

  Definition catch_missing (action : effect W O E) :=
    filter_exception (optional_result action).

  Lemma filter_at action w raw mid out after :
    effect_at action w raw mid ->
    filter_exception action w out after <-> filter_result raw mid out after.
  Proof.
    intros Hraw. split.
    - intros (r & first & Hstep & Hnext). by apply Hraw in Hstep as [-> ->].
    - intros Hnext. exists raw, mid. split; last done. by apply Hraw.
  Qed.

  Lemma capture_found action w value after :
    catch_missing action w (Returned (Some value)) after <->
      action w (Returned value) after.
  Proof.
    split.
    - intros ([item|e] & mid & Hraw & Hfilter).
      + destruct Hfilter as [He ->]. injection He as <-. apply chain_returned in Hraw.
        destruct Hraw as (x & first & Hget & He & ->). by injection He as ->.
      + rewrite /filter_result in Hfilter. destruct (matches e);
          destruct Hfilter as [He _]; discriminate.
    - intros Hget. exists (Returned (Some value)), after. split; last done.
      apply chain_returned. by exists value, after.
  Qed.

  Lemma capture_absent action w after :
    catch_missing action w (Returned None) after <->
      exists e mid, action w (Raised e) mid /\ matches e = true /\ clear e mid after.
  Proof.
    split.
    - intros ([item|e] & mid & Hraw & Hfilter).
      + destruct Hfilter as [He ->]. injection He as <-. apply chain_returned in Hraw.
        destruct Hraw as (x & first & Hget & He & _). discriminate.
      + rewrite /filter_result in Hfilter. destruct (matches e) eqn:Hmatch;
          destruct Hfilter as [He Hd]; last discriminate.
        apply chain_raised in Hraw as [Hget|(x & first & Hget & Hbad & _)]; last discriminate.
        by exists e, mid.
    - intros (e & mid & Hget & Hmatch & Hd). exists (Raised e), mid.
      split; [apply chain_raised; by left|by rewrite /filter_result Hmatch].
  Qed.

  Lemma capture_error action w e after :
    catch_missing action w (Raised e) after <->
      action w (Raised e) after /\ matches e = false.
  Proof.
    split.
    - intros ([item|err] & mid & Hraw & Hfilter).
      + destruct Hfilter as [He _]. discriminate.
      + rewrite /filter_result in Hfilter. destruct (matches err) eqn:Hmatch;
          destruct Hfilter as [He Hd]; first discriminate.
        injection He as <-. subst mid. apply chain_raised in Hraw as [Hget|(x & first & Hget & Hbad & _)];
          [done|discriminate].
    - intros [Hget Hmatch]. exists (Raised e), after.
      split; [apply chain_raised; by left|by rewrite /filter_result Hmatch].
  Qed.
End Filter.
