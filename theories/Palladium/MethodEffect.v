From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Length.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Execution Binding Named NamedRuns
  SlotProgram.

Local Open Scope string_scope.

(* An effective slot can invoke a callback before returning a scalar.
   A raised exception bypasses both the return and its conversion. *)
Definition raw_method_result {Id} (answer : Z) (r : api_result unit Id) : outcome Id :=
  match r with Returned _ => Returned answer | Raised e => Raised e end.

Definition method_result {Id} (limit : Z) (fault : Id) (answer : Z) (r : api_result unit Id) :=
  convert_scalar limit fault (raw_method_result answer r).

Section Body.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable fault : Id.
  Local Notation machine := (named_machine (Name := string) m).
  Local Notation checked := (convert_scalar (maximum m) fault).
  Local Notation result := (method_result (maximum m) fault).
  Implicit Types (x : Id) (w after : W) (answer : Z) (f : F).

  Definition method_start f answer x :=
    NamedFrame [("self",x)] [] (NCall f "self" (NReturnConstant answer)).

  Definition method_trace f answer x w raw after n :=
    language.nsteps (Λ := machine) n ([method_start f answer x],(w,None)) []
      ([NamedFinished raw],(after,pending_error raw)).

  Lemma method_execution f answer x w r after :
    invoke_callback m f x w r after ->
    method_trace f answer x w (raw_method_result answer r) after
      (match r with Returned _ => 2 | Raised _ => 1 end).
  Proof.
    intros Hact. destruct r as [[]|e].
    - eapply named_prepend; first by eapply NCallStep with (v := x) (r := Returned tt).
      eapply named_prepend; first apply NConstantStep. exact (language.nsteps_refl _).
    - eapply named_prepend; last exact (language.nsteps_refl _).
      by eapply NCallStep with (v := x) (r := Raised e).
  Qed.

  Theorem method_safe f answer x w :
    enabled (invoke_callback m f) x w ->
    adequate (Λ := machine) NotStuck (method_start f answer x) (w,None)
      (λ out σ, ∃ r, out = raw_method_result answer r ∧ σ.2 = pending_error r ∧
        invoke_callback m f x w r σ.1).
  Proof.
    intros (r & after & Hrun). apply frame_adequate.
    - eexists _, _. eapply NCallStep with (v := x) (r := r); [done|exact Hrun].
    - intros q τ Hstep. inversion Hstep; subst.
      lazymatch goal with
      | Hfetch : fetch _ _ = Some _, Hact : invoke_callback _ _ ?y _ ?res _ |- _ =>
        simpl in Hfetch; injection Hfetch as <-;
        destruct res as [[]|e];
        [apply frame_adequate; [eexists _, _; apply NConstantStep|];
          intros p υ Hlast; inversion Hlast; subst;
          apply final_adequate; by exists (Returned tt)
        |apply final_adequate; by exists (Raised e)]
      end.
  Qed.

  Definition invoke_method f answer x w out after :=
    ∃ raw n, method_trace f answer x w raw after n ∧ out = checked raw.

  Theorem invoke_method_exact f answer x w out after :
    invoke_method f answer x w out after <->
    ∃ r, invoke_callback m f x w r after ∧ out = result answer r.
  Proof.
    split.
    - intros (raw & n & Htrace & ->).
      have Hready : enabled (invoke_callback m f) x w.
      { inversion Htrace as [|k initial middle stop obs tail Hstep Hrest]; subst.
        destruct (Correspondence.named_singleton _ _ _ _ _ Hstep) as (q & τ & _ & _ & Hfirst).
        inversion Hfirst; subst.
        lazymatch goal with
        | Hfetch : fetch _ _ = Some _, Hact : invoke_callback _ _ ?y _ ?res ?z |- _ =>
          simpl in Hfetch; injection Hfetch as <-; by exists res, z
        end. }
      have Hrun : rtc (erased_step (Λ := machine))
        ([method_start f answer x],(w,None)) ([NamedFinished raw],(after,pending_error raw)).
      { apply erased_steps_nsteps. by exists n, []. }
      destruct (adequate_result _ _ _ _ (method_safe f answer x w Hready) [] _ raw Hrun)
        as (r & -> & _ & Hact). by exists r.
    - intros (r & Hact & ->).
      eexists _, _. split; [exact (method_execution _ answer _ _ _ _ Hact)|done].
  Qed.

  (* The table is consulted on the slot selected at entry. If the
     callback rewrites the slot, that affects the next lookup. *)
  Variable implementations : Slot -> option (F * Z).

  Definition method_entries k :=
    match implementations k with
    | Some (f,answer) => invoke_method f answer
    | None => invoke_length m k
    end.

  Definition effectful_methods := runtime_layer m (invoke_callback m) method_entries.

  Theorem method_dispatch k f answer x w out after :
    lookup_length m w x = Some k -> implementations k = Some (f,answer) ->
    (size_action effectful_methods x w out after <->
      ∃ r, invoke_callback m f x w r after ∧ out = result answer r).
  Proof.
    intros Hslot Hentry. rewrite -invoke_method_exact. split.
    - intros Hcall. have Hrun : method_entries k x w out after := known_slot Hslot Hcall.
      by rewrite /method_entries Hentry in Hrun.
    - intros Hrun. eapply Dispatch; first exact Hslot.
      change (method_entries k x w out after). by rewrite /method_entries Hentry.
  Qed.

  Lemma fallback_dispatch x w out after :
    (∀ k, lookup_length m w x = Some k -> implementations k = None) ->
    (size_action effectful_methods x w out after <-> size_action m x w out after).
  Proof.
    intros Hnone. split; intros [e final Hmissing Herror|k r final Hslot Hcall].
    - by eapply Missing.
    - eapply Dispatch; first exact Hslot. change (method_entries k x w r final) in Hcall.
      by rewrite /method_entries (Hnone _ Hslot) in Hcall.
    - by eapply Missing.
    - eapply Dispatch; first exact Hslot. change (method_entries k x w r final).
      by rewrite /method_entries (Hnone _ Hslot).
  Qed.
End Body.
