From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Interop Lookup Constants BuiltinHasattr.
From SnakeEyes.Palladium Require Import Expression FrameSteps GetattrGuard.

(* Calls to hasattr and getattr have the same two evaluated argument
   slots. They can have different ownership effects even on success.
   Identify the actual callable before using the checked presence path. *)
Module Hasattr.
  Section Guard.
    Context {W Id : Type}.
    Variable strings : text_model W Id Id.
    Variable known : W -> Id -> bool.
    Variable api : expression_runtime W Id.
    Variable constants : constant_model W Id Id.
    Variable model : lookup_model W Id Id.
    Local Notation candidate := (Getattr.candidate strings known).

    Definition dispatch f xs w :=
      match candidate f xs w with
      | Some (x,n) => BuiltinPresence.read constants model x n w
      | None => call_object api f xs w
      end.
    Definition specialize := replace_calls api dispatch.

    Definition evidence :=
      ∀ w f x n, known w f = true -> is_Some (payload strings w n) -> ∀ r t,
        call_object api f [x;n] w r t <-> BuiltinPresence.read constants model x n w r t.

    Lemma same_call :
      evidence -> ∀ f xs w r t,
      dispatch f xs w r t <-> call_object api f xs w r t.
    Proof.
      intros H f xs w r t. unfold dispatch.
      destruct (candidate f xs w) as [[x n]|] eqn:Hhit; last done.
      apply Getattr.hit in Hhit as (-> & Hf & Hn). symmetry. by apply H.
    Qed.

    Variable returns_value : W -> Id -> bool.
    Variable bad : list Id -> W -> Id -> W -> Prop.

    (* The caller can pass either builtin at a single site. Layering
       the guards preserves the original uncaptured operator on misses. *)
    Lemma followed_by_get :
      evidence -> Getattr.evidence strings returns_value api model bad ->
      Getattr.evidence strings returns_value specialize model bad.
    Proof.
      intros H Hget. constructor; last exact (Getattr.text_lookup _ _ _ _ _ Hget).
      intros w f Hf xs r t.
      eapply iff_trans; first exact (same_call H f xs w r t).
      exact (Getattr.identified _ _ _ _ _ Hget w f Hf xs r t).
    Qed.
  End Guard.
End Hasattr.
