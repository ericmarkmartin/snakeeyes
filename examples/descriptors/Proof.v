From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef DescriptorDefs Descriptors.
From SnakeEyes.CAPI Require Import Binary Descriptors.
From SnakeEyes.Examples.Descriptors Require Import Code.

Definition constructor kind : loc -> function :=
  match kind with
  | InstanceMethod => impl_client_method
  | ClassMethod => impl_client_class
  | Member => impl_client_member
  | GetSet => impl_client_getset
  end.

Section Clients.
  Context `{!refinedcG Σ} {W O Fn C E : Type}.
  Variable m : descriptor_model W O Fn C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable context : C -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable callbacks : getset_def Fn C -> iProp Σ.
  Local Notation make := (create_api m runtime receiver owned N address context code callbacks).
  Local Notation wrap := (wrapper_api m runtime receiver owned).

  Lemma wp_create kind client api :
    fntbl_entry client (constructor kind api) -∗ make kind api -∗ make kind client.
  Proof.
    have Hbody : constructor kind api = binary_forwarder api by destruct kind.
    rewrite Hbody. iIntros "#Hfn #Hapi !>" (p q cls d w H) "Hp #Hd Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p q cls d w with "[//] Hp Hd Hw").
  Qed.

  Lemma wp_wrapper client api :
    fntbl_entry client (impl_client_wrapper api) -∗ wrap api -∗ wrap client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x self w H) "Hp Hq Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p q x self w with "[//] Hp Hq Hw").
  Qed.
End Clients.
