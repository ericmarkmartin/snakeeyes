From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ModuleDef ExtensionDef ModuleCreation.
From SnakeEyes.Iris Require Import Contract Effects ModuleCreation.
From SnakeEyes.CAPI Require Import Unary Binary Binding ObjectCall ModuleDef ExtensionDef.

Definition create_call api (a : loc * val) :=
  Call (Val api) [Val a.1; Val a.2].

Definition spec_call api (a : loc * loc * val) :=
  Call (Val api) [Val a.1.1; Val a.1.2; Val a.2].

Definition version (v : val) n := val_to_Z v i32 = Some n.
Definition stable_version := i2v abi_version i32.
Lemma stable_version_ok : version stable_version abi_version.
Proof. done. Qed.

Section Creation.
  Context `{!refinedcG Σ} {W O Fn E : Type}.
  Variable m : creation W O loc Fn E.
  Variable typ : loc.
  Variable env : profile Σ Fn.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Let base := header (numbers (ext m)) typ.
  Let decl := declaration env.
  Let limit := max_int ssize_t.

  Definition create_api api :=
    single_spec m limit runtime base decl version (object_binding owned (create_call api)).

  Definition from_spec_api api :=
    multi_spec m limit runtime base decl receiver version (object_binding owned (spec_call api)).

  Definition create_stable api :=
    single_abi m limit runtime base decl (object_binding owned (call_ptr api)).

  Definition from_spec_stable api :=
    multi_abi m limit runtime base decl receiver
      (object_binding owned (λ a : loc * loc, call_pair api a.1 a.2)).

  Lemma wp_create_abi api d w :
    can_init (numbers (ext m)) limit d w ->
    create_api api -∗ base w d -∗ decl d (body (ext m) d) -∗ runtime w None -∗
    run_effect runtime (object_binding owned (create_call api)) (d,stable_version)
      (single m limit d abi_version) w (λ _ after, base after d ∗ decl d (body (ext m) d))%I.
  Proof.
    apply (run_single_abi m limit runtime base decl version _ d _ w stable_version_ok).
  Qed.

  Lemma wp_from_spec_abi api d h spec w :
    can_init (numbers (ext m)) limit d w ->
    from_spec_api api -∗ base w d -∗ decl d (body (ext m) d) -∗ receiver h spec -∗
    runtime w None -∗
    run_effect runtime (object_binding owned (spec_call api)) (d,h,stable_version)
      (multi m limit d spec abi_version) w
      (λ _ after, base after d ∗ decl d (body (ext m) d) ∗ receiver h spec)%I.
  Proof.
    apply (run_multi_abi m limit runtime base decl receiver version _ d h _ spec w stable_version_ok).
  Qed.
End Creation.
