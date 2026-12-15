From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup ProxyLookup.
From SnakeEyes.Iris Require Import Contract Effects Realization Loan ItemCalls FilteredLookup.

(* Resolve the backing receiver once. The loan restores exactly the
   outer caller's resources when the delegated getter returns, including
   when it raises or changes the world. The key passes through unchanged. *)
Section Forward.
  Context {Σ : gFunctors} {O E : Type}.
  Local Notation args := (O * O)%type.
  Local Notation result := (api_result O E).
  Variable resolve : binding Σ O O.
  Variable read : binding Σ args result.

  Definition relay : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run resolve a.1 (λ y, run read (y,a.2) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand resolve with "H"). iIntros (y) "H".
    by iApply (run_wand read with "H Hk").
  Defined.

  Lemma realize_relay : realizable resolve -> realizable read -> realizable relay.
  Proof.
    iIntros (Hresolve Hread [x k] Φ) "H".
    iMod (Hresolve x _ with "H") as (y) "H". by iApply (Hread (y,k)).
  Qed.

  Context {W : Type}.
  Variable target : W -> O -> option O.
  Variable inner : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable outer backing key hold : O -> iProp Σ.

  Definition capture :=
    (□ ∀ x w, outer x -∗ runtime w None -∗
      run resolve x (λ y, ⌜y = source target w x⌝ ∗ backing y ∗
        (backing y -∗ outer x) ∗ runtime w None))%I.

  Lemma forward_item :
    capture -∗ item_call_spec runtime backing key hold (get inner Item) read -∗
    item_call_spec runtime outer key hold (get (forwarded target inner) Item) relay.
  Proof.
    iIntros "#Hresolve #Hread !>" (x k w) "Hx Hk Hw".
    iApply (run_wand resolve with "(Hresolve Hx Hw)").
    iIntros (y) "(-> & Hy & Hclose & Hw)".
    iApply (run_effect_wand with "(Hread Hy Hk Hw)").
    iIntros (out after _) "(Hy & Hk & Hr)". iFrame. by iApply "Hclose".
  Qed.

  Lemma forward_get :
    capture -∗
    strong_get_spec inner Item runtime unicode (pair_loan backing key) hold read -∗
    strong_get_spec (forwarded target inner) Item runtime unicode (pair_loan outer key) hold relay.
  Proof. rewrite !item_get_exact. apply forward_item. Qed.
End Forward.
