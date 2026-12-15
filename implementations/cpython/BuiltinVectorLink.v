From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects MethodDef CFunctions.
From SnakeEyes.CAPI Require Import Binary Reference VectorCount PointerArray MethodDef CFunctions.
From SnakeEyes.CPython Require Import CFunctionView Thread VectorFields VectorDispatchFrame
  VectorDispatch VectorSingle VectorOneFrame VectorOneArg BuiltinVectorFrame BuiltinInvoke BuiltinVector.

Section Known.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : vector_symbols.
  Variable t : loc.

  Lemma native_single_source api :
    fntbl_entry api (onearg_body env) -∗ thread_get runtime (vc_get env) t -∗
    single_source runtime env t api true.
  Proof.
    iIntros "Hfn Hget". iIntros (p q w Φ) "Hw Hcall".
    iApply (wp_onearg_setup with "Hfn Hget Hw").
    iIntros (s bytes raw Hraw) "[Hscratch Hargs] Hw".
    iApply (wp_wand with "(Hcall [] Hargs Hw)"); first done.
    iIntros (r) "[Hargs Hpost]". by iFrame.
  Qed.

  (* A known non-null target selects the direct path in the dispatcher. *)
  Lemma wp_known_single offset api p q slot info w (action : effect W O E) (R : iProp Σ) :
    single_source runtime env t api offset -∗
    vd_entries runtime owned env t -∗ vector_fields p (Some slot) info -∗ runtime w None -∗
    (∀ args v, ⌜val_to_Z v u64 = Some (encode_count 1 offset)⌝ -∗
      vector_fields p (Some slot) info -∗ pointer_array args (1/2) [q] -∗ runtime w None -∗
      WP vector_public (fn_loc slot) p args v NULL_loc {{ r,
        pointer_array args (1/2) [q] ∗ R ∗ object_post runtime owned (action w) r }}) -∗
    WP call_pair api p q {{ r, R ∗ object_post runtime owned (action w) r }}.
  Proof.
    iIntros "Hsource Hdispatch Hfields Hw Hcall".
    iApply ("Hsource" with "Hw"). iIntros (args raw Hraw) "Hargs Hw".
    iApply (wp__PyObject_VectorcallTstate _ _ _ _ _ _ _ _ _ _ Hraw with "Hdispatch").
    iExists (Some slot), info. iFrame "Hfields". iIntros "Hfields".
    iPoseProof ("Hcall" $! args raw with "[] Hfields Hargs Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hargs & HR & Hpost)".
    iDestruct "Hpost" as (out after Hrun) "Hnew". iExists out, after.
    iFrame "Hnew". iIntros "Hnew". iFrame "Hargs HR". iExists out, after. by iFrame.
  Qed.
End Known.

Section Registered.
  Context `{!refinedcG Σ} {W O E Fn : Type}.
  Variable check : effect W unit E.
  Variable runtime nested : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable entered : iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable pointer_of : W -> O -> loc.
  Variable env : builtin_vector_symbols.
  Variable t : loc.
  Local Notation fields := (builtin_fields N address code live pointer_of).
  Local Notation ref := (reference receiver).

  Lemma bv_borrowed (b : builtin O Fn) w :
    (∀ s, exposed_self b = Some s -> live w s ∧ (pointer_of w s).2 ≠ 0) ->
    borrowed live pointer_of w (exposed_self b)
      (val_of_loc (bv_self (definition b) (stored_location pointer_of w b))).
  Proof.
    rewrite /bv_self /exposed_self /stored_location.
    destruct (static_method _); first by intros _; apply val_to_of_loc.
    destruct (stored_self b) as [s|]; last by intros _; apply val_to_of_loc.
    intros Hlive. destruct (Hlive s eq_refl) as [Hs Hnz].
    by split; [|split; [apply val_to_of_loc|]].
  Qed.

  Theorem wp_cfunction_vectorcall_O offset api h b args v p y fn w invoke :
    address (callback_code b) = fn_loc fn ->
    val_to_Z v u64 = Some (encode_count 1 offset) ->
    (forall mid, check w (Returned tt) mid -> mid = w) ->
    fntbl_entry api (bv_body env true) -∗ bv_entries check runtime nested entered env t -∗
    callback_api nested receiver owned live pointer_of invoke (address (callback_code b)) -∗
    fields h w b -∗ pointer_array args (1/2) [p] -∗ ref p y -∗ runtime w None -∗
    WP vector_public api h args v NULL_loc {{ r,
      pointer_array args (1/2) [p] ∗ fields h w b ∗ ref p y ∗
      object_post runtime owned (Effects.chain check (λ _, invoke (exposed_self b) y) w) r }}.
  Proof.
    iIntros (Haddr Hv Hsame) "Hapi Hentries Hcallback Hfields Harray Hy Hw".
    iDestruct "Hfields" as (ml) "(Hml & #Hentry & Hself & %Hlive)".
    iPoseProof (wp_cfunction_vectorcall check runtime nested owned entered N address code env t
      true api h args v _ (1/2)%Qp p ml (definition b) (stored_location pointer_of w b)
      fn w (ref p y) (invoke (exposed_self b) y) Hv ltac:(by destruct offset) Haddr with
      "Hapi Hentries Hml Hentry Hself Harray Hw Hy [Hcallback]") as "H".
    { iIntros (mid Hcheck) "Hy Hw". have -> := Hsame mid Hcheck.
      iEval (rewrite Haddr) in "Hcallback".
      by iApply (wp_invoke _ _ _ _ _ _ _ _ _ _ _ _ (bv_borrowed b w Hlive)
        with "Hcallback Hy Hw"). }
    iApply (wp_wand with "H"). iIntros (v') "(Hml & Hself & Harray & Hy & Hpost)".
    iFrame "Harray Hy Hpost". iExists ml. by iFrame "Hml Hentry Hself".
  Qed.
End Registered.
