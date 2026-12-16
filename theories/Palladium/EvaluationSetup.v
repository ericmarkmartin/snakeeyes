From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects FrameScopes Evaluation.

Section Temporary.
  Context {W A B Id E : Type}.
  Variable drop : Id -> option E -> W -> W -> Prop.

  (* If preparation fails the temporary is released with the error
     pending. Otherwise the activation inherits the cleanup obligation. *)
  Definition prepare_temporary (fn : Id) (init : effect W A E) : effect W (Id * A) E :=
    λ w out u,
      match out with
      | Returned (actual,a) => actual = fn ∧ init w (Returned a) u
      | Raised e => ∃ t, init w (Raised e) t ∧ drop fn (Some e) t u
      end.

  Definition finish_temporary (enter : A -> effect W B E) (pair : Id * A) :=
    cleanup drop pair.1 (enter pair.2).

  Lemma cleanup_after_preparation fn init enter w out u :
    cleanup drop fn (chain init enter) w out u <->
    chain (prepare_temporary fn init) (finish_temporary enter) w out u.
  Proof.
    split.
    - intros (last & ([a|e] & ready & Hinit & Hnext) & Hdrop).
      + exists (Returned (fn,a)),ready. split; first done. by exists last.
      + destruct Hnext as [-> ->]. exists (Raised e),u. split; last done. by exists ready.
    - intros ([[g a]|e] & ready & Hinit & Hnext).
      + destruct Hinit as [-> Hinit]. destruct Hnext as (last & Hbody & Hdrop).
        exists last. split; last done. by exists (Returned a),ready.
      + destruct Hinit as (last & Hfail & Hdrop). destruct Hnext as [-> ->].
        exists last. split; last done. by exists (Raised e),last.
  Qed.

  Lemma continue_equivalent (first : effect W A E) (left right : A -> effect W B E) :
    (∀ a w r u, left a w r u <-> right a w r u) ->
    ∀ w r u, chain first left w r u <-> chain first right w r u.
  Proof.
    intros H w r u. split; intros ([a|e] & mid & Hfirst & Hrest).
    all: try (exists (Raised e),mid; done).
    all: exists (Returned a),mid; split; first done.
    all: by apply H.
  Qed.
End Temporary.

Section Evaluate.
  Context {W A Id : Type}.
  Variable m : evaluator W A Id Id.
  Local Notation drop := (FrameScopes.release (frames m)).

  Definition prepare_invoke desc ns args names :=
    chain (construct m desc) (λ fn, prepare_temporary drop fn (prepare m fn ns args names)).
  Definition finish_invoke := finish_temporary drop (eval_frame m).

  Lemma invoke_prepared desc ns args names w out u :
    invoke m desc ns args names w out u <->
    chain (prepare_invoke desc ns args names) finish_invoke w out u.
  Proof.
    rewrite /invoke /prepare_invoke chain_assoc.
    apply continue_equivalent. intros fn mid r t. apply cleanup_after_preparation.
  Qed.

  Definition prepare_code env :=
    chain (Evaluation.resolve m (global_dict env)) (λ b,
      prepare_invoke (Constructor (compiled env) (global_dict env) b None None None)
        (locals env) (arguments empty) None).

  Theorem eval_code_prepared env w out u :
    eval_code m env w out u <-> chain (prepare_code env) finish_invoke w out u.
  Proof.
    rewrite /eval_code /prepare_code chain_assoc.
    apply continue_equivalent. intros b mid r t. apply invoke_prepared.
  Qed.
End Evaluate.
