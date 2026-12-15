From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Dictionary.
From SnakeEyes.Iris Require Import Contract Keyed Reference OptionalObject.

Section Dictionary.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable model : dict_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.

  Definition valid w x (_ : O) := dictionary model w x.

  Definition get_spec policy :=
    borrow_spec runtime receiver receiver valid denotes live address (dict_get model policy).

  Definition ref_spec :=
    keyed_spec runtime receiver receiver valid (lookup_value model).

  Definition promoted p q x k w r :=
    (receiver p x ∗ receiver q k ∗ ∃ out after, ⌜lookup_value model x k w out after⌝ ∗
      optional_owned denotes owns (encode_result id None out).1 r ∗
      runtime after (pending_error out))%I.

  (* Promote before doing anything that might invalidate the borrow.
     For both kinds of null, the indication of an exception survives. *)
  Lemma run_promote get retain p q x k w :
    dictionary model w x ->
    get_spec Checked get -∗ promote_spec runtime denotes owns live address retain -∗
    receiver p x -∗ receiver q k -∗ runtime w None -∗
    run get (p,q) (λ v, run retain v (promoted p q x k w)).
  Proof.
    iIntros (Hd) "#Hget #Hretain Hp Hq Hw".
    iPoseProof ("Hget" $! (p,q) (x,k) w with "[//] [Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (v) "[[Hp Hq] H]".
    iDestruct "H" as (out after Hget Hb) "Hw".
    apply (checked_lookup model Checked x k w _ _ eq_refl) in Hget.
    iPoseProof ("Hretain" $! v (encode_result id None out).1 after (pending_error out)
      with "[//] Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "[Hr Hw]".
    rewrite /promoted. iFrame "Hp Hq". iExists out, after. by iFrame.
  Qed.
End Dictionary.
