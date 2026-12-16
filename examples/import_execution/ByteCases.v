From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram ByteExecution
  ByteProgram ExecScene ByteScene ByteTrace.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition RegisteredResult
  ScalarLoan ImportExecution ByteExample.
From SnakeEyes.CAPI Require Import CString AsciiConversion CStringShares Reference ImportExecution ByteBinding.
From SnakeEyes.Examples.ImportExecution Require Import Code Proof Bytes.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Examples.ImportExecution.Execution.

Definition form k := match k with
  | Plain => NoPaths
  | Explicit | BadSourceOnly => SourcePath
  | _ => BothPaths
  end.
Definition valid k (w : world stage nat) co := w.1 = initial k ∧ co = code.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (stage * option nat)}.
  Variable runtime : world stage nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation pool := CacheScene.pool.
  Local Notation model k := (ByteProgram.counted (operations k)).
  Local Notation args := (loans receiver).

  Definition services k :=
    (fntbl_entry client (bytes_client (form k) api) ∗
      compact (model k) (valid k) runtime receiver owned (form k) api)%I.

  Definition finished k :=
    (∃ γ η,group_facts γ (records pool) ∗ caller γ k ∗
      CountedTransition.counted γ pool η
        (close (with_release (retire k)) (outcome k) (final k))
        initial_roots (pending (outcome k)))%I.

  Theorem wp_case k ptrs rs :
    services k -∗ args ptrs (argument k) -∗ runtime (initial k,rs) None -∗
    WP bytes_call (form k) client ptrs {{ v,args ptrs (argument k) ∗
      Execution.reply runtime owned rs (outcome k) (final k) v ∗ finished k }}.
  Proof.
    iIntros "Hcall Ha Hw".
    have Hv : valid k (initial k,rs) (ByteExecution.code (argument k)) by done.
    have Hform : allows (form k) (path (argument k)) (cached (argument k)) by destruct k.
    iMod (begin_case k) as (γ η) "(Hfacts & Hcaller & Hg)".
    iPoseProof (wp_graph_closed (operations k) (valid k) runtime receiver owned (form k)
      client api table pool γ η scalar ptrs (argument k) (initial k) rs initial_roots
      (outcome k) (final k) (ByteExample.services k) Hv Hform (recorded k)
      with "Hcall Ha Hw Hcaller Hg") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hcaller & Hg)".
    iExists γ,η. by iFrame.
  Qed.

  Corollary wp_partial ptrs rs :
    services BadSource -∗ args ptrs (argument BadSource) -∗ runtime (initial BadSource,rs) None -∗
    WP bytes_call BothPaths client ptrs {{ v,args ptrs (argument BadSource) ∗
      optional_ref owned None v ∗ runtime (final BadSource,rs) (Some decode_error) ∗
      ⌜history (final BadSource) =
        [NameBytes encoded;FileBytes cache_bytes;FileBytes failed_bytes;
         Drop key (Some decode_error);Drop cache_id (Some decode_error)]⌝ ∗ finished BadSource }}.
  Proof.
    iIntros "Hcall Ha Hw". iPoseProof (wp_case BadSource ptrs rs with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.

  Corollary wp_late_retirement ptrs rs :
    services SourceRetired -∗ args ptrs (argument SourceRetired) -∗
    runtime (initial SourceRetired,rs) None -∗
    WP bytes_call BothPaths client ptrs {{ v,args ptrs (argument SourceRetired) ∗
      optional_ref owned (Some module_id) v ∗
      runtime (final SourceRetired,rs ⊎ {[+ module_id +]}) None ∗
      ⌜ExecScene.slot (final SourceRetired) = CacheScene.Missing⌝ ∗ finished SourceRetired }}.
  Proof.
    iIntros "Hcall Ha Hw". iPoseProof (wp_case SourceRetired ptrs rs with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.


  (* All three string arguments can point into exactly the same
     allocation. Fractional permissions are proof data and have no
     effect on the emitted call. Recover the entire original share
     while retaining a fourth occurrence of the decoded identity. *)
  Corollary wp_shared p q h rs :
    services Shared -∗ name (p,q) encoded -∗ receiver h code -∗
    runtime (initial Shared,rs) None -∗
    WP bytes_call BothPaths client ((p,q),h,(p,q),(p,q)) {{ v,
      name (p,q) encoded ∗ receiver h code ∗ optional_ref owned (Some key) v ∗
      runtime (final Shared,rs ⊎ {[+ key +]}) None ∗ finished Shared }}.
  Proof.
    iIntros "Hcall Hname Hco Hw".
    iDestruct (name_shares with "Hname") as "[Hname Hp]".
    iDestruct (name_shares with "Hp") as "[Hp Hc]".
    iPoseProof (wp_case Shared ((p,(q/2)%Qp),h,(p,(q/2/2)%Qp),(p,(q/2/2)%Qp))
      rs with "Hcall [Hname Hco Hp Hc] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "((Hname & $ & Hp & Hc) & [$ $] & $)".
    iApply (join_name with "Hname [Hp Hc]").
    by iApply (join_name with "Hp Hc").
  Qed.
End Cases.
