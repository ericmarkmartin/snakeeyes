From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects CacheProgram EffectProgram HookFetch.
From SnakeEyes.Iris Require Import Contract Ownership RegisteredReply RegisteredProbe
  RegisteredRequired OptionalObject RequiredResult.
From SnakeEyes.CAPI Require Import Binding Exception OptionalObject HandleTable ProbeLink.

Section Link.
  Context {S : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable tab : table Id.
  Local Notation current := (registered γ pool η).
  Local Notation read := (RegisteredProbe.entry (S:=S) γ η).
  Local Notation kind := (RegisteredProbe.kind (S:=S) pool).

  Definition probe := returns tab read.

  Theorem occurred fn :
    probe fn -∗ occurred_spec current (λ w e,address tab (kind w e)) fn.
  Proof.
    iIntros "H". iApply (occurred_api tab read current kind fn with "[] H").
    iApply RegisteredProbe.implement.
  Qed.

  Theorem branch fn :
    probe fn -∗ indicator_spec current pointer_test (indicator_entry fn).
  Proof.
    iIntros "H". iApply (ProbeLink.branch tab read current kind fn with "[] H").
    iApply RegisteredProbe.implement.
  Qed.

  Variable explain : S -> Id * S.
  Local Notation issue := (RegisteredRequired.report γ pool η explain).
  Local Notation diagnostic := (reported (counted_error explain)).

  Definition report := returns tab issue.

  Theorem reporter fn :
    ready pool explain -> report fn -∗
    report_spec (indicator_entry fn) current pointer_value diagnostic.
  Proof.
    iIntros (Hready) "H". iApply (ProbeLink.reporter tab issue current diagnostic fn with "[] H").
    by iApply report_ok.
  Qed.
End Link.
