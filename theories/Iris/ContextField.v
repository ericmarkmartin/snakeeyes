From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Exception Errors ExceptionFields
  CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Contract Ownership Argument Loan OperatorPhase
  CountedTransition RegisteredReply RegisteredRoots RegisteredContext
  Realization RealizeHint RealizePublication ExceptionFields.
Require SnakeEyes.Iris.ExceptionSlot.

(* The older context vocabulary is kept directly unfoldable. Its
   derived rules use ExceptionSlot at [Link ContextLink]. *)

(* One receiver and one visible context slot. A handle to the receiver
   borrows a root. The argument to SetContext contributes a distinct
   occurrence whenever non-null. All other protected fields are framed. *)
Section Field.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Local Notation src := (owner site).
  Local Notation get := (linked m ContextLink).
  Definition context w := get w src.
  Local Notation current := (storage γ η site context).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation field := (Link ContextLink).
  Local Notation instance w := (instance_of (view m) w src).
  Definition visible w err := (∃ rs,current w rs err)%I.
  Definition receiver p x := (⌜p = src ∧ x = src⌝ ∗ root γ x)%I.
  Definition reference value v := (⌜v = value⌝ ∗ held value)%I.
  Definition identifies := ∀ w e,instance w = Some e -> e = src.

  Definition read := getter γ η site context.

  Lemma get_ok :
    identifies -> ⊢ getter_spec m visible receiver reference field read.
  Proof. exact (ExceptionSlot.get_ok γ η site m field). Qed.

  Variable write : W -> option Id -> W.
  Variable drop : binding Σ Id unit.

  Definition commits := ∀ w value,instance w = Some src ->
    commit m field src value w (write w value).

  (* The old value's release sees the replacement. The relation may
     install another value, subject to exchanging the roots and edges
     again. Both indicator and ordinary obligations must be returned. *)
  Definition release_spec :=
    (□ ∀ w rs err x,root γ x -∗ current w (register rs (Some x)) err -∗
      run drop x (λ _,∃ t,⌜release_field m err x w t⌝ ∗ current t rs err))%I.

  Definition finish := optional_binding drop identity_binding.
  Definition setter := loan_binding (swap γ η site context write) finish.

  Lemma realize_setter : realizable drop -> realizable setter.
  Proof. exact (ExceptionSlot.realize_setter γ η site m field write drop). Qed.

  Lemma finish_ok w rs err old :
    release_spec -∗ held old -∗ current w (register rs old) err -∗
    run finish old (λ _,∃ t,⌜clear_effect (release_field m err) old w t⌝ ∗
      current t rs err)%I.
  Proof. exact (ExceptionSlot.finish_ok γ η site m field drop w rs err old). Qed.

  (* The exact counted rule keeps the publication and release stages
     separate, so callers can also establish stronger postconditions. *)
  Theorem set_counted w rs err new :
    context (write w new) = new ->
    release_spec -∗ held new -∗ current w (register rs new) err -∗
    run setter (src,new) (λ _,∃ t,
      ⌜clear_effect (release_field m err) (context w) (write w new) t⌝ ∗
      current t rs err)%I.
  Proof. exact (ExceptionSlot.set_counted γ η site m field write drop w rs err new). Qed.

  Theorem set_ok :
    identifies -> commits ->
    release_spec -∗ set_link_spec m visible receiver reference ContextLink setter.
  Proof. exact (ExceptionSlot.set_ok γ η site m field write drop ContextLink eq_refl). Qed.
End Field.
