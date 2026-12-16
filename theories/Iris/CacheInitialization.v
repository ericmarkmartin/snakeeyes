From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache CacheAccess.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods LengthConversion OperatorPhase
  Loan Consumption ScalarLoan ResultLoan OptionalScope Realization RealizeEffects.

Section Initialization.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : cache W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation borrow := (together hold hold).
  Local Notation release := (release_value (module_ops m)).
  Local Notation operate := (loan_operation runtime hold).
  Local Notation fetch := (operate (accepted_ref hold)).
  Variable spec flag : binding Σ O (api_result (option O) E).
  Variable test : binding Σ O (api_result bool E).
  Variable invoke : binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.

  (* The truth-test loan survives the call and is returned before
     dropping the specification. The result remains an ordinary bool. *)
  Definition read_flag := scope_binding false flag test drop.
  Definition read_spec := scope_binding false spec read_flag drop.
  Definition waited := chain_binding invoke (cleanup_binding (pure_binding (λ _,tt)) drop).

  Definition wait_if name : binding Σ bool (api_result unit E) :=
    dependent_binding (λ needed : bool, if needed then reindex_binding waited (λ _, name)
      else pure_binding (λ _, tt)).

  Definition ensure := dependent_binding (λ a : O * O,
    chain_binding (reindex_binding read_spec snd) (wait_if a.1)).

  Lemma implement_initializing :
    fetch (spec_lookup m) spec -∗ fetch (flag_lookup m) flag -∗
    operate scalar (truth m) test -∗ drop_value_spec runtime hold release drop -∗
    operate scalar (initializing m) read_spec.
  Proof.
    iIntros "#Hspec #Hflag #Htest #Hdrop".
    iApply (implement_scope runtime hold hold scalar (spec_lookup m) (flag_value m)
      release false spec read_flag drop with "[] Hspec [] Hdrop"); first done.
    by iApply (implement_scope runtime hold hold scalar (flag_lookup m) (truth m)
      release false flag test drop with "[] Hflag Htest Hdrop").
  Qed.

  Lemma implement_wait :
    operate hold (wait m) invoke -∗ drop_value_spec runtime hold release drop -∗
    operate scalar (λ name, chain (wait m name) (discard m)) waited.
  Proof.
    iIntros "#Hwait #Hdrop".
    iApply (chain_consumer with "Hwait").
    iApply (consume_release runtime hold scalar (λ _,succeed tt) _ release drop with "[] Hdrop").
    iIntros "!>" (tmp w) "Htmp Hw". iExists w. by iFrame.
  Qed.

  (* Both loans are returned even when the lookup, truth test or wait
     fails. Each successful temporary has already been released. *)
  Theorem implement_ensure :
    fetch (spec_lookup m) spec -∗ fetch (flag_lookup m) flag -∗
    operate scalar (truth m) test -∗ operate hold (wait m) invoke -∗
    drop_value_spec runtime hold release drop -∗
    loan_operation runtime borrow scalar (λ a, ensure_initialized m a.1 a.2) ensure.
  Proof.
    iIntros "#Hspec #Hflag #Htest #Hwait #Hdrop".
    iPoseProof (implement_initializing with "Hspec Hflag Htest Hdrop") as "#Hinit".
    iPoseProof (implement_wait with "Hwait Hdrop") as "#Hinvoke".
    iIntros "!>" ([name obj] w) "[Hname Hobj] Hw".
    iApply (run_chain runtime read_spec (wait_if name) obj (initializing m obj)
      (λ needed : bool, if needed then chain (wait m name) (discard m) else succeed tt)
      w _ _ with "[Hname Hobj Hw]").
    - iApply (run_effect_frame with "Hname (Hinit Hobj Hw)").
    - iIntros (e mid _) "[Hname [Hobj _]]". by iFrame.
    - iIntros ([] mid _) "[Hname [Hobj _]] Hw".
      + iApply (run_effect_wand runtime waited name _ _ _ _ with "(Hinvoke Hname Hw)").
        iIntros (out after _) "[Hname Hout]". by iFrame.
      + iExists mid. by iFrame.
  Qed.

  Lemma realize_ensure :
    realizable spec -> realizable flag -> realizable test ->
    realizable invoke -> realizable drop -> realizable ensure.
  Proof.
    intros Hspec Hflag Htest Hwait Hdrop.
    have Hinit : realizable read_spec.
    { apply realize_scope; [done|by apply realize_scope|done]. }
    have Hdone : realizable waited.
    { apply realize_chain; first done. apply realize_cleanup; [apply realize_pure|done]. }
    have Hif name : realizable (wait_if name).
    { intros [] Φ.
      - exact (Hdone name Φ).
      - iIntros "H". by iExists (Returned tt). }
    intros [name obj] Φ. exact (realize_chain _ _ Hinit (Hif name) obj Φ).
  Qed.
End Initialization.
