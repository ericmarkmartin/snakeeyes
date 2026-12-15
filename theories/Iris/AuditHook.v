From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Audit.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods OperatorPhase LengthConversion RootedCleanup.

(* __cantrace__ may invoke a descriptor and a truth test. A successful
   lookup owns a temporary value. Drop it before dispatch, including
   when the truth test itself failed. *)
Section Hook.
  Context {Σ : gFunctors} {W O C E : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation args := (O * O * O)%type.
  Local Notation status := (api_result unit E).
  Local Notation result := (api_result O E).
  Local Notation flag := (api_result bool E).
  Local Notation find h := (optional_lookup (lookup m) Attribute h (trace_key m)).
  Variable attr : binding Σ O (api_result (option O) E).
  Variable test : binding Σ O flag.
  Variable drop : binding Σ O unit.
  Variable switch : binding Σ tracing unit.
  Variable call : binding Σ args result.

  Definition attr_spec :=
    (□ ∀ h w, hold h -∗ runtime w None -∗
      run_effect runtime attr h (find h) w
        (λ out _, hold h ∗ success_refs (accepted_ref hold) out))%I.
  Definition test_spec :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime test x (truth m x) w (λ _ _, hold x))%I.
  Definition switch_spec :=
    (□ ∀ mode err w, runtime w err -∗ run switch mode (λ _, ∃ after,
      ⌜trace m mode err w after⌝ ∗ runtime after err))%I.
  Definition call_spec :=
    (□ ∀ h name args w, hold h -∗ hold name -∗ hold args -∗ runtime w None -∗
      run_effect runtime call (h,name,args) (python_call m h name args) w
        (λ out _, hold h ∗ hold name ∗ hold args ∗ success_refs hold out))%I.
  Definition services :=
    (attr_spec ∗ test_spec ∗ drop_value_spec runtime hold (release m) drop ∗
      switch_spec ∗ call_spec)%I.

  Definition check : binding Σ O flag :=
    chain_binding attr (dispatch (λ hit,
      match hit with
      | None => finish (Returned false)
      | Some x => Bind.invoke (cleanup_binding test drop) x finish
      end)).

  Lemma permission h w :
    attr_spec -∗ test_spec -∗ drop_value_spec runtime hold (release m) drop -∗
    hold h -∗ runtime w None -∗
    run_effect runtime check h (can_trace m h) w (λ _ _, hold h).
  Proof.
    iIntros "#Hattr #Htest #Hdrop Hh Hw".
    iApply (run_chain with "(Hattr Hh Hw)").
    - by iIntros (e final _) "[$ _]".
    - iIntros ([x|] mid _) "[Hh Hx] Hw"; last by iExists mid; iFrame.
      iApply (run_and_drop with "Hdrop").
      iApply (run_effect_wand with "(Htest Hx Hw)"). by iIntros (out done _) "Hx"; iFrame.
  Qed.

  Definition invoke_hook (a : args) : binding Σ bool result :=
    dispatch (λ can : bool,
      if can then Bind.invoke switch Resume (λ _,
        Bind.invoke call a (λ out, Bind.invoke switch Suppress (λ _, finish out)))
      else Bind.invoke call a finish).

  Lemma invoke_ready h name argv can w :
    switch_spec -∗ call_spec -∗ hold h -∗ hold name -∗ hold argv -∗ runtime w None -∗
    run_effect runtime (invoke_hook (h,name,argv)) can (Audit.invoke m h name argv can) w
      (λ out _, hold h ∗ hold name ∗ hold argv ∗ success_refs hold out).
  Proof.
    iIntros "#Hswitch #Hcall Hh Hname Ha Hw".
    destruct can; last by iApply ("Hcall" with "Hh Hname Ha Hw").
    iApply (run_wand with "(Hswitch Hw)"). iIntros (_) "H".
    iDestruct "H" as (start Hresume) "Hw".
    iApply (run_wand with "(Hcall Hh Hname Ha Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hcall) "[Hroots Hw]".
    iApply (run_wand with "(Hswitch Hw)"). iIntros (_) "H".
    iDestruct "H" as (final Hsuppress) "Hw". iExists final.
    iFrame. iPureIntro. by exists start,mid.
  Qed.

  Definition notify a : binding Σ bool status :=
    chain_binding (invoke_hook a) (cleanup_binding (pure_binding (λ _, tt)) drop).

  Definition entry : binding Σ args status :=
    dispatch (λ a, Bind.invoke (chain_binding check (notify a)) a.1.1 finish).

  Definition spec (one : binding Σ args status) :=
    (□ ∀ h name argv w, hold h -∗ hold name -∗ hold argv -∗ runtime w None -∗
      run_effect runtime one (h,name,argv) (one_hook m h name argv) w
        (λ _ _, hold h ∗ hold name ∗ hold argv))%I.

  Theorem install : services -∗ spec entry.
  Proof.
    iIntros "(#Hattr & #Htest & #Hdrop & #Hswitch & #Hcall) !>"
      (h name argv w) "Hh Hname Ha Hw".
    iPoseProof (permission h w with "Hattr Htest Hdrop Hh Hw") as "H".
    iPoseProof (run_effect_frame runtime _ _ _ _ _ (hold name ∗ hold argv)%I
      with "[$Hname $Ha] H") as "H".
    iApply (run_chain with "H").
    - by iIntros (e final _) "[[$ $] $]".
    - iIntros (can mid _) "[[Hname Ha] Hh] Hw".
      iPoseProof (invoke_ready h name argv can mid with "Hswitch Hcall Hh Hname Ha Hw") as "H".
      iApply (run_chain with "H").
      + by iIntros (e final _) "($ & $ & $ & _)".
      + iIntros (x done _) "(Hh & Hname & Ha & Hx) Hw".
        iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H".
        iDestruct "H" as (final Hrel) "Hw". iExists final. iFrame.
        iPureIntro. by exists done.
  Qed.
End Hook.
