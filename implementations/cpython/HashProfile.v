From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number MethodHash.
From SnakeEyes.CAPI Require Import Unary Number.
From SnakeEyes.CPython Require Import HashCode HashFailure HashDispatch HashApi.

Section Profile.
  Context `{!refinedcG Σ}.
  Context {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable locate : hash_slot S -> addr.
  Variable describes : W -> Id -> loc -> Prop.
  Variable env : hash_env.
  Variable diagnostic : hash_error.

  Local Notation handler :=
    (hash_handler_spec runtime receiver (hash_lookup profile) (hash_handler profile) locate).

  Definition hash_implementation api : iProp Σ :=
    (hash_code api env ∗
     fntbl_entry (hash_missing env) (hash_failure_body diagnostic (hash_get_type env)) ∗
     ⌜hash_missing env = fn_loc (locate DisabledHash)⌝)%I.

  Definition hash_representation : iProp Σ :=
    (hash_access runtime receiver (hash_lookup profile) (type_ready profile)
       locate describes env ∗
     hash_format_call runtime receiver (disabled profile) diagnostic None)%I.

  (* Only callbacks on reachable slots have an execution obligation.
     DisabledHash shares CPython's actual diagnostic with the miss path. *)
  Definition hash_dependencies : iProp Σ :=
    (hash_prepare_spec runtime receiver (hash_lookup profile) (type_ready profile)
       (prepare_type profile) locate describes env ∗
     handler PythonHash ∗ handler BuiltinIntegerHash ∗ ∀ s, handler (NativeHash s))%I.

  Lemma disabled_hash_handler :
    hash_missing env = fn_loc (locate DisabledHash) ->
    hash_not_implemented_spec runtime receiver (disabled profile) (hash_missing env) -∗
    handler DisabledHash.
  Proof.
    intros Haddr. iIntros "#Hmissing !>" (p x w) "_ Hp Hw". rewrite -Haddr.
    iPoseProof ("Hmissing" with "Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & $ & H)".
    iDestruct "H" as (e after He) "Hw". iExists (Raised e), after. iSplit; last by iFrame.
    iPureIntro. by exists e.
  Qed.

  Theorem wp_profile_hash api :
    hash_implementation api -∗ hash_representation -∗ hash_dependencies -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api ∗
    hash_not_implemented_spec runtime receiver (disabled profile) (hash_missing env).
  Proof.
    iIntros "(#Hcode & #Herror & %Haddr) [#Haccess #Hformat]
      (#Hprepare & #Hpython & #Hinteger & #Hnative)".
    iPoseProof "Hcode" as "(_ & #Hget & _)".
    iPoseProof (wp_PyObject_HashNotImplemented with "Herror Hget Hformat") as "#Hmiss".
    iFrame "Hmiss". iApply (wp_PyObject_Hash with "Hcode Haccess Hprepare [] Hmiss").
    iIntros (s). destruct s; [done|done| |by iApply "Hnative"].
    by iApply (disabled_hash_handler with "Hmiss").
  Qed.
End Profile.
