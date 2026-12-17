From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods Argument ItemCalls Interop.
From SnakeEyes.Palladium Require Import DescriptorContract.

Section Service.
  Context {Σ : gFunctors} {W Id E Frame Native X A : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable service : Id.
  Variable entry : binding Σ (Id * list Id) (api_result Id E).
  Variable pack : X -> A -> list Id.
  Variable left : X -> iProp Σ.
  Variable right : A -> iProp Σ.

  Definition registered_args :=
    reindex_binding entry (λ p : X * A, (service,pack p.1 p.2)).

  (* Repackage the positional loans while the binding retains the
     registered entry's own root. The equivalence counts occurrences
     even when all arguments refer to a single object. *)
  Theorem args_service (action : X -> A -> effect W Id E) :
    (∀ x args, positional_refs hold (pack x args) ⊣⊢ left x ∗ right args) ->
    (∀ x args w r t, call m service (pack x args) w r t -> action x args w r t) ->
    call_spec m runtime hold entry -∗
    item_call_spec (registered_state runtime hold service) left right hold action registered_args.
  Proof.
    intros Hpack Haction. iIntros "#Hentry !>" (x args w) "Hx Hargs [Hs Hw]".
    iPoseProof ("Hentry" $! service (pack x args) w with "Hs [Hx Hargs] Hw") as "Hcall".
    { rewrite Hpack. by iFrame. }
    iApply (run_wand entry with "Hcall"). iIntros (out) "Hr".
    iDestruct "Hr" as (after Hrun) "((Hs & Hrefs & Hresult) & Hw)".
    iEval (rewrite Hpack) in "Hrefs". iDestruct "Hrefs" as "[Hx Hargs]".
    iExists after. iSplit; first by iPureIntro; apply Haction. by iFrame.
  Qed.
End Service.
