From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.Iris Require Import Contract Effects Realization RealizeEffects
  MethodIndex LongOrder.
Require SnakeEyes.Iris.HashInteger.

Section Realize.
  Context {Σ : gFunctors} {O E : Type}.
  Variable read : binding Σ O integer_view.
  Variable retain release : binding Σ O unit.
  Variable call : binding Σ O (api_result O E).
  Variable fail : binding Σ O (api_result (O * Z) E).
  Variable warn : binding Σ O (api_result unit E).

  Lemma realize_payload :
    realizable read -> realizable (HashInteger.payload_binding read).
  Proof.
    iIntros (Hread x Φ) "H". iMod (Hread x _ with "H") as (seen) "H".
    destruct seen; by iExists _.
  Qed.

  Lemma realize_validate_index :
    realizable read -> realizable fail -> realizable warn -> realizable release ->
    realizable (validate_binding read fail warn release).
  Proof.
    iIntros (Hread Hfail Hwarn Hdrop x Φ) "H".
    iMod (Hread x _ with "H") as ([|n|n]) "H".
    - iMod (Hfail x _ with "H") as (out) "H".
      iMod (Hdrop x _ with "H") as (_) "H". by iExists out.
    - by iExists (Returned (x,n)).
    - iMod (Hwarn x _ with "H") as ([u|e]) "H".
      + by iExists (Returned (x,n)).
      + iMod (Hdrop x _ with "H") as (_) "H". by iExists (Raised e).
  Qed.

  Lemma realize_acquire_index validate :
    realizable read -> realizable retain -> realizable call -> realizable validate ->
    realizable (acquire_binding read retain call validate).
  Proof.
    iIntros (Hread Hretain Hcall Hvalidate x Φ) "H".
    iMod (Hread x _ with "H") as ([|n|n]) "H".
    - by iApply (realize_chain _ _ Hcall Hvalidate).
    - iMod (Hretain x _ with "H") as (_) "H". by iExists (Returned (x,n)).
    - iMod (Hretain x _ with "H") as (_) "H". by iExists (Returned (x,n)).
  Qed.

  Lemma realize_method_signed order report :
    realizable read -> realizable retain -> realizable call -> realizable fail ->
    realizable warn -> realizable release -> realizable report ->
    realizable (signed_binding report release (HashInteger.payload_binding read)
      (acquire_binding read retain call (validate_binding read fail warn release)) order).
  Proof.
    intros Hread Hretain Hcall Hfail Hwarn Hdrop Hreport.
    apply realize_signed; try done; first by apply realize_payload.
    apply realize_acquire_index; try done. by apply realize_validate_index.
  Qed.
End Realize.
