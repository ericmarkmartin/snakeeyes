From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ImportLevel.
From SnakeEyes.Iris Require Import Contract ImportLevel ImportResult.
From SnakeEyes.CAPI Require Import Reference ObjectCall ImportLevel Precondition.

Section Direct.
  Context `{!refinedcG Σ}.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation take := (λ p x,live_argument receiver p (Some x)).

  Definition direct_call api p :=
    import_call id api (p,NULL_loc,NULL_loc,NULL_loc,i2v 0 i32).

  Definition direct_api api :=
    direct_spec m runtime take (object_binding owned (direct_call api)).

  (* A binding for this call shape needs to support only the validated
     names. The same direct_spec is available for logical handles. *)
  Lemma direct_equiv api :
    direct_api api ⊣⊢
    (□ ∀ p key w, ⌜plain_name m key w⌝ -∗ take p key -∗ runtime w None -∗
      WP direct_call api p {{ v, take p key ∗ object_post runtime owned
        (direct_result m key w) v }})%I.
  Proof.
    exact (object_when_equiv runtime take owned (direct_call api)
      (plain_name m) (direct_result m)).
  Qed.

  Lemma restrict_object api :
    object_api m runtime receiver owned api -∗ direct_api api.
  Proof.
    rewrite direct_equiv. iIntros "#Hapi !>" (p key w (s & Htext & Hne & Hdot)) "Hp Hw".
    by iApply (wp_top_level m runtime receiver owned api p key s w Htext Hne Hdot
      with "Hapi Hp Hw").
  Qed.
End Direct.
