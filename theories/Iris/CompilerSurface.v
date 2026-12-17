From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Evaluation Compilation CompilerModes
  CompilerAgreement CompilerSurface.
From SnakeEyes.Iris Require Import Contract Compilation CompilerModes.

Section Services.
  Context {Σ : gFunctors} {S A Id T Str M : Type}.
  Variable c : callbacks S Id T.
  Variable ev : evaluator S A Id Id.
  Variable chars name : S -> Id -> option text.
  Variable source_of : T -> text.
  Variable state : S -> option Id -> iProp Σ.
  Variable bytes : Str -> text -> iProp Σ.
  Variable mode : M -> option start -> Prop.
  Local Notation m := (model c ev chars name source_of).

  (* Both directions preserve the returned resources. This allows
     clients proved with the full compiler contract to use an exact
     callback model, and conversely. *)
  Theorem equivalence entry :
    matches c ev chars source_of -> certified c ev chars name source_of ->
    compile_spec m state bytes mode entry ⊣⊢
      spec (public c) state bytes mode entry.
  Proof.
    intros H Hcode. rewrite projection. iSplit.
    - iApply (CompilerModes.refine (project m) state bytes mode _ entry
        (CompilerSurface.reflect _ _ _ _ _ H)).
    - iApply (CompilerModes.refine (public c) state bytes mode _ entry
        (λ k a,CompilerAgreement.specialize c m k a (agreement _ _ _ _ _ H Hcode))).
  Qed.
End Services.
