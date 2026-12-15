From iris.program_logic Require Import language.
From SnakeEyes.Palladium Require Import Language Named Lowering Identity PairAnalysis ResolveLabels.

Section Check.
  Context `{EqDecision Name} {G : Type}.
  Variable select : G -> paired_call.

  Definition analyze_resolved mode limit profile (a b : Name) info body :=
    match lower [a;b] [] body with
    | Some c => analyze_pair mode limit profile info (resolve_code select c)
    | None => None
    end.
End Check.

Lemma ordinary_resolution `{EqDecision Name} mode limit profile (a b : Name) info body :
  analyze_resolved id mode limit profile a b info body =
    analyze_named_pair mode limit profile a b info body.
Proof.
  rewrite /analyze_resolved /analyze_named_pair.
  destruct (lower _ _ _); last done. by rewrite resolve_identity.
Qed.
