From Stdlib Require Import String ssreflect Lia.
From stdpp Require Import list.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Named Expression ExpressionMachine
  ExpressionFrame FrameChecked FramePositional PositionalLoans.

Local Open Scope string_scope.

(* def use(name, test, keep, x):
       return test(x, name)

   The name and test are ordinary parameters. The code reorders the
   borrowed operands and preserves the unread argument during the call. *)
Module PairFrame.
  Definition args := ["x";"name"].
  Definition params := ["name";"test";"keep";"x"].
  Definition code := [ReadLocal 1;ReadLocal 3;ReadLocal 0;InvokeObject 2].

  Section Frame.
    Context {Id : Type}.
    Variable ident : Id.
    Definition body := positional_body ident params "test" args.
    Lemma checked : check_frame body 4 = true.
    Proof. done. Qed.
    Lemma lowered (n f keep x : Id) : lower_frame body [n;f;keep;x] = Some code.
    Proof. done. Qed.
    Lemma arguments n f keep x :
      supplied (body_locals body [n;f;keep;x]) args [x;n].
    Proof. by repeat constructor. Qed.

    Context {W : Type}.
    Variable api : expression_runtime W Id.
    Theorem result n f keep x w out t :
      frame_execution body api [n;f;keep;x] w out t <->
        call_object api f [x;n] w out t.
    Proof.
      by apply (positional_execution api _ _ _ _ _ _ _ _ _ _ _
        (lowered n f keep x) eq_refl (arguments n f keep x)).
    Qed.

    Context {Σ : gFunctors}.
    Variable runtime : W -> option Id -> iProp Σ.
    Variable hold : Id -> iProp Σ.
    Variable invoke : binding Σ (Id * list Id) (api_result Id Id).
    Local Notation refs := (positional_refs hold).
    Theorem execute n f keep x w :
      item_call_spec runtime hold refs hold (call_object api) invoke -∗
      hold ident -∗ refs [n;f;keep;x] -∗ runtime w None -∗
      run_effect runtime invoke (f,[x;n]) (frame_execution body api [n;f;keep;x]) w
        (λ out _, hold ident ∗ refs [n;f;keep;x] ∗ success_refs hold out).
    Proof.
      apply (PositionalLoans.execute api _ _ _ ident params "test" args code);
        [apply lowered|done|apply arguments|].
      by repeat constructor; set_solver.
    Qed.
  End Frame.

  (* Distinct local names can contain the same identity. Conversely
     a single occurrence cannot supply both arguments in f(x,x)
     without another loan or a separate reference acquisition. *)
  Example insufficient {Id} (f x : Id) : ¬ [f;x;x] ⊆+ [f;x].
  Proof. intros H%submseteq_length. cbn in H. lia. Qed.
End PairFrame.
