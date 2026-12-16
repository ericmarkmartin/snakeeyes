From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples Participants CallExecution.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeHistory NativeResume
  NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackExecution.

Section Bound.
  Context {W Id : Type}.
  Variable syms : symbols.
  Implicit Types (act : effect (W * state) Id Id) (w : W) (n : nat).

  (* The public and private worlds have a fixed outcome on every return.
     The concrete state is relational, since fresh slot addresses may vary.
     Enough space supplies a witness, not a bound on all executions. *)
  Definition call_bound act w n out after :=
    ∀ σ, linked syms σ ->
      (∀ r u τ, act (w,σ) r (u,τ) -> r = out ∧ u = after ∧ preserved σ τ) ∧
      (capacity σ n -> ∃ τ, act (w,σ) out (after,τ) ∧ preserved σ τ).

  Lemma bound_redirect act next w mid n out after :
    (∀ σ r t, act (w,σ) r t <-> next (mid,σ) r t) ->
    call_bound next mid n out after -> call_bound act w n out after.
  Proof.
    intros Hswitch H σ Hlink. destruct (H _ Hlink) as [Hall Hrun]. split.
    - intros r u τ. rewrite Hswitch. by apply Hall.
    - intros Hspace. destruct (Hrun Hspace) as (τ & Hnext & Hstable).
      exists τ. by rewrite Hswitch.
  Qed.

  Lemma bound_local act w out after :
    (∀ σ r t, act (w,σ) r t <-> r = out ∧ t = (after,σ)) ->
    call_bound act w 0 out after.
  Proof.
    intros H σ _. split.
    - intros r u τ. rewrite H. intros [-> [= -> ->]]. split; [done|split; [done|apply preserved_refl]].
    - intros _. exists σ. rewrite H. split; [done|apply preserved_refl].
  Qed.
End Bound.

Section Methods.
  Context {W Id Frame A B : Type}.
  Variable choose : Id -> list Id -> W * state -> destination Frame callback.
  Variable python : participant (W * state) Id Id Frame A B.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W -> W.
  Variable fallback : positional W Id Id.
  Local Notation p := (mixed choose python (methods ptr syms retain fallback)).
  Local Notation m := (stack_semantics p).
  Local Notation code kind := (method_body syms kind).

  Lemma bound_echo f x w :
    (∀ σ, choose f [x] (w,σ) = NativeEntry Echo) ->
    call_bound syms (call m f [x]) w 1 (Returned x) (retain x w).
  Proof.
    intros Hchoose σ Hlink. split.
    - intros r u τ. rewrite (call_selected m f [x] (w,σ) _ (Hchoose σ))
        (execute_echo choose python ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
      intros [-> [-> (a & b & hs & Hslots & Hfree)]]. split; first done. split; first done.
      eapply returned_pair; [|exact Hslots|apply preserved_refl|exact Hfree]. done.
    - intros Hroom.
      destruct (reserve_capacity (code Echo) NULL_loc (address_of ptr x) σ 0 eq_refl Hroom)
        as (a & b & hs & Hslots & _).
      destruct (resume_pair (code Echo) _ _ _ _ _ _ _ eq_refl Hslots (preserved_refl _))
        as (τ & Hfree & Hstable).
      exists τ. split; last done.
      rewrite (call_selected m f [x] (w,σ) _ (Hchoose σ))
        (execute_echo choose python ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
      split; first done. split; first done. by exists a,b,hs.
  Qed.

  Lemma bound_relay f x w n out after :
    (∀ σ, choose f [x] (w,σ) = NativeEntry Relay) ->
    call_bound syms (call m x []) w n out after ->
    call_bound syms (call m f [x]) w (S n) out after.
  Proof.
    intros Hchoose Hsub σ Hlink. split.
    - intros r u τ. rewrite (call_selected m f [x] (w,σ) _ (Hchoose σ))
        (execute_relay choose python ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
      intros (a & b & hs & mid & Hslots & Hcall & Hfree).
      destruct (proj1 (Hsub (entry_state σ hs) Hlink) _ _ _ Hcall) as [-> [-> Hmid]].
      split; first done. split; first done.
      eapply returned_pair; [|exact Hslots|exact Hmid|exact Hfree]. done.
    - intros Hroom.
      destruct (reserve_capacity (code Relay) NULL_loc (address_of ptr x) σ n eq_refl Hroom)
        as (a & b & hs & Hslots & Hnext).
      destruct (proj2 (Hsub (entry_state σ hs) Hlink) Hnext) as (mid & Hcall & Hmid).
      destruct (resume_pair (code Relay) _ _ _ _ _ _ _ eq_refl Hslots Hmid)
        as (τ & Hfree & Hstable).
      exists τ. split; last done.
      rewrite (call_selected m f [x] (w,σ) _ (Hchoose σ))
        (execute_relay choose python ptr syms retain fallback _ _ _ _ _ _ _ Hlink).
      by exists a,b,hs,mid.
  Qed.
End Methods.
