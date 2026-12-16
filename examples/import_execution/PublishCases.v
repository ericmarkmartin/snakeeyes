From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram ExecScene ByteScene
  PublishScene PublishTrace.
From SnakeEyes.Iris Require Import Ownership PublishExample.
From SnakeEyes.CAPI Require Import Binary AsciiConversion CStringShares Reference.
From SnakeEyes.Examples.ImportExecution Require Import Published.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Examples.ImportExecution.Execution.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (stage * option nat)}.
  Variable runtime : world stage nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client make invoke drop : loc.
  Local Notation services k := (Published.services (compiler k) executor (valid k) runtime
    receiver owned client make invoke drop).
  Local Notation reply := (Execution.reply runtime owned).

  (* The model run resolves and publishes actual logical handles.
     The C proof assumes services respecting the corresponding
     counted contracts on its own world and pointer representation. *)
  Theorem wp_case k h q rs :
    services k -∗ name h (source k) -∗ name q (raw k) -∗ runtime (initial k,rs) None -∗
    WP call_pair client h.1 q.1 {{ v,name h (source k) ∗ name q (raw k) ∗
      reply rs (outcome k) (final k) v ∗ finished k }}.
  Proof.
    iIntros "Hcall Hs Hk Hw".
    iMod (PublishExample.closed k) as "Hmodel".
    iPoseProof (wp_outcome (compiler k) executor (valid k) runtime receiver owned
      client make invoke drop h q (argument k) (initial k) rs (outcome k) (final k)
      (ByteScene.initialized Plain) (ByteScene.readable Plain) (ByteScene.decoded Plain)
      (PublishScene.ready k) (recorded k)
      with "Hcall Hs Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $)". by iFrame.
  Qed.

  Corollary wp_audit_rejection h q rs :
    services Denied -∗ name h (source Denied) -∗ name q encoded -∗
    runtime (initial Denied,rs) None -∗
    WP call_pair client h.1 q.1 {{ v,name h (source Denied) ∗ name q encoded ∗
      optional_ref owned None v ∗ runtime (final Denied,rs) (Some bad_metadata) ∗
      ⌜ExecScene.slot (final Denied) = CacheScene.Old⌝ ∗ finished Denied }}.
  Proof.
    iIntros "Hcall Hs Hk Hw".
    iPoseProof (wp_case Denied h q rs with "Hcall Hs Hk Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & [$ $] & $)".
  Qed.

  Corollary wp_wrong_encoding h q rs :
    services WrongEncoding -∗ name h (source WrongEncoding) -∗ name q invalid -∗
    runtime (initial WrongEncoding,rs) None -∗
    WP call_pair client h.1 q.1 {{ v,name h (source WrongEncoding) ∗ name q invalid ∗
      optional_ref owned None v ∗ runtime (final WrongEncoding,rs) (Some decode_error) ∗
      ⌜history (final WrongEncoding) = compilation WrongEncoding ++
        [NameBytes invalid;Drop code (Some decode_error)]⌝ ∗ finished WrongEncoding }}.
  Proof.
    iIntros "Hcall Hs Hk Hw".
    iPoseProof (wp_case WrongEncoding h q rs with "Hcall Hs Hk Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & [$ $] & $)".
  Qed.

  (* The old module dictionary disappears and its finalizer evicts
     the new cache value. The importer has already retained a second
     occurrence of the code. Releasing the temporary leaves that one. *)
  Corollary wp_code_result h q rs :
    services SelfResult -∗ name h (source SelfResult) -∗ name q encoded -∗
    runtime (initial SelfResult,rs) None -∗
    WP call_pair client h.1 q.1 {{ v,name h (source SelfResult) ∗ name q encoded ∗
      optional_ref owned (Some (generated SelfResult)) v ∗
      runtime (final SelfResult,rs ⊎ {[+ generated SelfResult +]}) None ∗
      ⌜ExecScene.slot (final SelfResult) = CacheScene.Missing⌝ ∗ finished SelfResult }}.
  Proof.
    iIntros "Hcall Hs Hk Hw".
    iPoseProof (wp_case SelfResult h q rs with "Hcall Hs Hk Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & $ & [$ $] & $)".
  Qed.

  Corollary wp_shared p q rs :
    services SharedInput -∗ name (p,q) encoded -∗ runtime (initial SharedInput,rs) None -∗
    WP call_pair client p p {{ v,name (p,q) encoded ∗ optional_ref owned (Some module_id) v ∗
      runtime (final SharedInput,rs ⊎ {[+ module_id +]}) None ∗ finished SharedInput }}.
  Proof.
    iIntros "Hcall Hname Hw".
    iDestruct (name_shares with "Hname") as "[Hs Hk]".
    iPoseProof (wp_case SharedInput (p,(q/2)%Qp) (p,(q/2)%Qp) rs
      with "Hcall Hs Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hs & Hk & [$ $] & $)".
    by iApply (join_name with "Hs Hk").
  Qed.
End Cases.
