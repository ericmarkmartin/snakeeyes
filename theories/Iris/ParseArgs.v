From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs.
From SnakeEyes.Iris Require Import Contract.

(* The same slot protocol serves direct calls, calls with a cursor,
   and keyword parsing. Missing optional outputs preserve the original
   contents. Successful writes yield borrows in the resulting world. *)
Record output_ops (Σ : gFunctors) (W O P V : Type) := OutputOps {
  before : list P -> list V -> iProp Σ;
  updated : W -> list V -> list (option O) -> list V;
  available : W -> O -> Prop
}.
Arguments OutputOps {Σ W O P V} _ _ _.
Arguments before {Σ W O P V} _.
Arguments updated {Σ W O P V} _.
Arguments available {Σ W O P V} _.

Section Output.
  Context {Σ : gFunctors} {W O P V E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : output_ops Σ W O P V.

  Definition result_slots w ps original (out : report O E) after :=
    (⌜(length (writes out) <= length ps)%nat⌝ ∗
     before storage ps (updated storage w original (writes out)) ∗
     ⌜match status out with
      | Returned _ => Forall (available storage after) (omap id (writes out))
      | Raised _ => True
      end⌝)%I.

  Definition result_post (action : W -> report O E -> W -> Prop) w ps vs out :=
    (∃ after, ⌜action w out after⌝ ∗ result_slots w ps vs out after ∗
       runtime after (pending (status out)))%I.

  Lemma untouched w ps vs out after :
    writes out = [] -> (forall old, updated storage w old [] = old) ->
    result_slots w ps vs out after -∗ before storage ps vs.
  Proof. iIntros (Hnone Hnil) "(_ & H & _)". by rewrite Hnone Hnil. Qed.
End Output.

Section Parse.
  Context {Σ : gFunctors} {W O E H F A P V : Type}.
  Variable m : parser W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : output_ops Σ W O P V.
  Variable reference : H -> option O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable cursor : A -> list P -> iProp Σ.

  Definition parse_spec how n (entry : binding Σ (H * F * A * list P) (report O E)) :=
    (□ ∀ h f a ps vs p bytes arg w,
      ⌜valid how p bytes arg ∧ arity p = n ∧ length ps = n⌝ -∗
      reference h arg -∗ name f bytes -∗ cursor a ps -∗
      before storage ps vs -∗ runtime w None -∗
      run entry (h,f,a,ps) (λ out, reference h arg ∗ name f bytes ∗ cursor a ps ∗
        result_post runtime storage (parse m how p arg) w ps vs out))%I.

  Lemma run_single_tuple entry h f a dest word bytes t x w :
    matches (Pattern 1 0 0) bytes -> contents (arrays m) TuplePayload w t = Some [x] ->
    parse_spec TupleInput 1 entry -∗ reference h (Some t) -∗ name f bytes -∗
    cursor a [dest] -∗ before storage [dest] [word] -∗ runtime w None -∗
    run entry (h,f,a,[dest]) (λ out,
      ⌜out = accepted [x] ∧ available storage w x⌝ ∗
      reference h (Some t) ∗ name f bytes ∗ cursor a [dest] ∗
      before storage [dest] (updated storage w [word] [Some x]) ∗ runtime w None)%I.
  Proof.
    iIntros (Hmatch Htuple) "#Hapi Harg Hname Hcur Hdest Hw".
    iPoseProof ("Hapi" $! h f a [dest] [word] (Pattern 1 0 0) bytes (Some t) w
      with "[] Harg Hname Hcur Hdest Hw") as "H".
    { iPureIntro. rewrite /valid /=. repeat split; try done. change (1 <= 8)%nat. lia. }
    iApply (run_wand with "H"). iIntros (out) "($ & $ & $ & H)".
    iDestruct "H" as (after Hparse) "[(_ & Hdest & %Hlive) Hw]".
    apply (one_tuple _ _ _ _ _ _ Htuple) in Hparse as [-> ->].
    simpl in Hlive. inversion Hlive; subst. by iFrame.
  Qed.

  Context {I : Type}.
  Variable optional_name : F -> option text -> iProp Σ.
  Variable count : I -> nat -> Prop.

  Definition unpack_spec n (entry : binding Σ (H * F * I * I * list P) (report O E)) :=
    (□ ∀ h f lo hi ps vs t label min max w,
      ⌜count lo min ∧ count hi max ∧ (min <= max <= n)%nat ∧ length ps = n⌝ -∗
      reference h (Some t) -∗ optional_name f label -∗ before storage ps vs -∗ runtime w None -∗
      run entry (h,f,lo,hi,ps) (λ out, reference h (Some t) ∗ optional_name f label ∗
        result_post runtime storage (unpack_tuple m min max t) w ps vs out))%I.
End Parse.
