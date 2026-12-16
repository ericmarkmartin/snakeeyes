From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments Interop.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Argument CallDispatch Interop.
From SnakeEyes.Palladium Require Import Expression KeywordPack KeywordExpression KeywordLoans.

Section Entry.
  Context {Σ : gFunctors} {W Id Frame Native : Type}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable service : Id -> vector_args Id -> effect W Id Id.
  Variable adapter : Id.
  Variable shape : keyword_shape.
  Local Notation input := (Id * vector_args Id)%type.
  Local Notation result := (api_result Id Id).

  Definition site_refs a := (hold adapter ∗ supplied_refs hold a)%I.
  Definition site_spec :=
    guarded_call_spec runtime hold site_refs (λ _ _ a, shape_of a = shape) service.
  Definition packed_entry (invoke : binding Σ (Id * list Id) result) :=
    reindex_binding invoke (λ x : input, (adapter, pack_arguments x.1 x.2)).

  (* A direct service can borrow a site that owns the hidden adapter.
     the unused loan passes straight back to the caller. *)
  Lemma direct_site entry :
    item_call_spec runtime hold (supplied_refs hold) hold service entry -∗ site_spec entry.
  Proof.
    iIntros "#H !>" (f args w _) "Hf [Ha Hargs] Hw".
    iApply (run_effect_wand with "(H Hf Hargs Hw)").
    by iIntros (out u _) "(Hf & Hargs & Hr)"; iFrame.
  Qed.

  (* The same contract can be implemented by a real call to the
     registered participant. Here its callable is also a borrowed
     operand and is returned after the nested dispatch. *)
  Theorem registered_entry api invoke :
    call_object api = call m -> provides_adapter api service adapter shape ->
    call_spec m runtime hold invoke -∗ site_spec (packed_entry invoke).
  Proof.
    intros Hcall Hinstalled. iIntros "#H !>" (f args w Hshape) "Hf [Ha Hargs] Hw".
    unfold provides_adapter in Hinstalled. rewrite Hcall in Hinstalled.
    iPoseProof ("H" $! adapter (pack_arguments f args) w with "Ha [Hf Hargs] Hw") as "Hrun".
    { rewrite /positional_refs /pack_arguments big_sepL_cons. by iFrame. }
    iApply (run_wand invoke with "Hrun").
    iIntros (out) "Hrun". iDestruct "Hrun" as (u Hstep) "[(Ha & Hrefs & Hout) Hu]".
    iEval (rewrite /positional_refs /pack_arguments big_sepL_cons) in "Hrefs".
    iDestruct "Hrefs" as "[Hf Hargs]". iExists u. iFrame.
    by iPureIntro; apply Hinstalled.
  Qed.
End Entry.
