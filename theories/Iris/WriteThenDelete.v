From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Mutation.
From SnakeEyes.Iris Require Import Contract Effects Mutation.

Definition write_then_delete {W O E} (m : write_model W O E) kind x key value :=
  chain (write_call m kind x key (Some value)) (λ _, write_call m kind x key None).

Section Composition.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> O -> iProp Σ.
  Variable m : write_model W O E.
  Variable kind : write_kind.
  Local Notation status := (api_result unit E).

  Definition combined_post p k q x key value w (out : status) : iProp Σ :=
    (receive p x ∗ receive k key ∗ receive q value ∗
      ∃ after, ⌜write_then_delete m kind x key value w out after⌝ ∗
        runtime after (pending out))%I.

  (* Reuse the original loans. A setter's success does not imply the
     following deletion will find the key or succeed. *)
  Lemma run_write_then_delete put remove p k q x key value w :
    write_allowed m kind w x key ->
    (∀ mid, write_call m kind x key (Some value) w (Returned tt) mid ->
      write_allowed m kind mid x key) ->
    set_spec runtime receive m kind put -∗ delete_spec runtime receive m kind remove -∗
    receive p x -∗ receive k key -∗ receive q value -∗ runtime w None -∗
    run put (p,k,q) (λ out, match out with
      | Returned _ => run remove (p,k) (combined_post p k q x key value w)
      | Raised e => combined_post p k q x key value w (Raised e)
      end).
  Proof.
    iIntros (Hvalid Hnext) "#Hput #Hremove Hp Hk Hq Hw".
    iPoseProof ("Hput" $! p k q x key value w with "[//] Hp Hk Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hput) "[(Hp & Hk & Hq) Hw]".
    destruct out as [[]|e].
    - have Hmid := Hnext mid Hput.
      iPoseProof ("Hremove" $! p k x key mid with "[//] Hp Hk Hw") as "H".
      iApply (run_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hremove) "[[Hp Hk] Hw]".
      rewrite /combined_post. iFrame "Hp Hk Hq". iExists after.
      iFrame. iPureIntro. by exists (Returned tt),mid.
    - rewrite /combined_post. iFrame "Hp Hk Hq". iExists mid.
      iFrame. iPureIntro. by exists (Raised e),mid.
  Qed.
End Composition.
