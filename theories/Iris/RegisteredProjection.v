From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result EffectProgram EffectProjection Objects CacheProgram
  CompilerProgram CompilerProjection EvalProgram.
From SnakeEyes.Iris Require Import GraphTransition RegisteredReply CompilerProgram EvalProgram.

(* Availability of a returned object or exception needs live
   identities. The containing heap may add fields, edges or records.
   This transport makes no claim to transfer ownership between heaps. *)
Section Support.
  Context `{Countable Id}.
  Variable src dst : object_heap Id.
  Definition covers := ∀ x,live src x -> live dst x.
  Hypothesis Hlive : covers.

  Lemma available_in x : available src x -> available dst x.
  Proof. destruct x; [apply Hlive|done]. Qed.

  Context {W S : Type}.
  Variable view : W -> S.

  Lemma transfer {A B} item (g : A -> EffectProgram.program S B Id)
      (f : A -> EffectProgram.program W B Id) :
    (∀ a w,(f a w).1 = (g a (view w)).1) ->
    ready src item g -> ready dst item f.
  Proof.
    intros Hresult Hsafe a w. apply available_in. rewrite Hresult. apply Hsafe.
  Qed.

  Lemma projected {A B} item (g : A -> EffectProgram.program S B Id)
      (f : A -> EffectProgram.program W B Id) :
    (∀ a,projects view (f a) (g a)) -> ready src item g -> ready dst item f.
  Proof. intros Hfit. apply transfer. intros a w. exact (proj1 (Hfit a w)). Qed.

  Theorem compiler_support {T} (base : CompilerProgram.callbacks S Id T)
      (c : CompilerProgram.callbacks W Id T) :
    projection view c base ->
    CompilerProgram.supported base src -> CompilerProgram.supported c dst.
  Proof.
    intros Hfit [Hfile Harena Haudit Hparse Hcode]. constructor.
    - exact (projected Some _ _ (path _ _ _ Hfit) Hfile).
    - exact (projected (λ _,None) _ _ (λ _ : unit,arena _ _ _ Hfit) Harena).
    - exact (projected (λ _,None) _ _ (audit _ _ _ Hfit) Haudit).
    - exact (projected (λ _,None) _ _ (parser _ _ _ Hfit) Hparse).
    - exact (projected Some _ _ (code _ _ _ Hfit) Hcode).
  Qed.

  Theorem evaluator_support {A} (base : EvalProgram.callbacks S A Id)
      (e : EvalProgram.callbacks W A Id) :
    (∀ g w,(find e g w).1 = (find base g (view w)).1) ->
    (∀ d w,(build e d w).1 = (build base d (view w)).1) ->
    (∀ x w,(prepare e x w).1 = (prepare base x (view w)).1) ->
    (∀ a w,(dispatch e a w).1 = (dispatch base a (view w)).1) ->
    EvalProgram.supported base src -> EvalProgram.supported e dst.
  Proof.
    intros Hfind Hb Hp Hd [Hbuiltins Hfunction Hactivation Hresult]. constructor.
    - exact (transfer Some _ _ Hfind Hbuiltins).
    - exact (transfer Some _ _ Hb Hfunction).
    - exact (transfer (λ _,None) _ _ Hp Hactivation).
    - exact (transfer Some _ _ Hd Hresult).
  Qed.
End Support.
