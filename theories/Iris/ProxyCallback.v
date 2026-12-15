From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup LookupProgram ProxyCallback.
From SnakeEyes.Iris Require Import Contract Ownership GraphTransition PoolCall
  LogicalLookup LookupProgram ProgramRun.

Section Clients.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation runtime := (state (W:=world) γ pool η).
  Local Notation hold := (root γ).
  Local Notation getter := (raw_get (read γ pool η program)).
  Local Notation optional := (raw_optional (lookup γ pool η program)).
  Local Notation check := (presence_call γ pool η program).
  Variable w : world.

  Lemma subscript_error :
    hold View -∗ hold KeyRaise -∗ runtime w None -∗
    run getter (View,KeyRaise) (λ v, ⌜v = None⌝ ∗ hold View ∗ hold KeyRaise ∗
      runtime (inserted KeyRaise w) (Some CallbackError))%I.
  Proof.
    iIntros "Hx Hk Hw".
    iPoseProof (run_get γ pool η program reserved_live View KeyRaise w with "Hx Hk Hw") as "H".
    iApply (run_wand getter with "H"). by iIntros (v) "($ & $ & $ & _ & $)".
  Qed.

  Lemma callback_optional (proxy : bool) :
    let x := if proxy then View else Dictionary in
    hold x -∗ hold KeyRaise -∗ runtime w None -∗
    run optional (x,KeyRaise) (λ pair,
      ⌜pair = ((if proxy then 0 else -1)%Z,None)⌝ ∗ hold x ∗ hold KeyRaise ∗
      runtime (if proxy then cleared w else inserted KeyRaise w)
        (if proxy then None else Some CallbackError))%I.
  Proof.
    iIntros (x) "Hx Hk Hw".
    iPoseProof (run_optional γ pool η program reserved_live x KeyRaise w
      with "Hx Hk Hw") as "H".
    iApply (run_wand optional with "H"). rewrite /x. destruct proxy;
      by iIntros (pair) "($ & $ & $ & _ & $)".
  Qed.

  Lemma marker_alias :
    hold View -∗ hold Marker -∗ runtime (cleared w) None -∗
    run optional (View,Marker) (λ pair,
      ⌜pair = (1%Z,Some Marker)⌝ ∗ hold View ∗ hold Marker ∗ hold Marker ∗
      runtime (Hash Marker :: cleared w) None)%I.
  Proof. exact (run_optional γ pool η program reserved_live View Marker (cleared w)). Qed.

  Lemma unmatched :
    hold View -∗ hold OtherRaise -∗ runtime w None -∗
    run (check Propagate) (View,OtherRaise) (λ r,
      ⌜r = Raised OtherError⌝ ∗ hold View ∗ hold OtherRaise ∗
      runtime (inserted OtherRaise w) (Some OtherError))%I.
  Proof. exact (run_presence γ pool η program reserved_live View OtherRaise w Propagate). Qed.

  Lemma construction_failure :
    hold View -∗ hold Exhaust -∗ runtime w None -∗
    run (check Propagate) (View,Exhaust) (λ r,
      ⌜r = Raised NoMemory⌝ ∗ hold View ∗ hold Exhaust ∗
      runtime (Construct Exhaust :: Hash Exhaust :: w) (Some NoMemory))%I.
  Proof. exact (run_presence γ pool η program reserved_live View Exhaust w Propagate). Qed.

  Lemma custom_key :
    hold CustomView -∗ hold KeyRaise -∗ runtime w None -∗
    run optional (CustomView,KeyRaise) (λ pair,
      ⌜pair = (1%Z,Some KeyRaise)⌝ ∗ hold CustomView ∗ hold KeyRaise ∗ hold KeyRaise ∗
      runtime (CustomRead KeyRaise :: w) None)%I.
  Proof. exact (run_optional γ pool η program reserved_live CustomView KeyRaise w). Qed.
End Clients.
