From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Methods Number HashInteger MethodHash.
From SnakeEyes.CAPI Require Import Number.
From SnakeEyes.CPython Require Import HashDispatch HashApi HashSlotCode HashSlotFrame
  MethodDispatch MethodCall MethodLookupFrame MethodLookupModel MethodLookup HashChoice HashFinish
  HashSlotClients HashMethodClients LongError LongHashClients.

Section Link.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned descriptor_owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable getter : A -> addr.
  Variable env : hash_symbols.
  Variable feature search : loc.
  Local Notation symbols := (hash_lookup_symbols env feature search).
  Local Notation methods := (hash_methods profile).
  Local Notation model := (validation profile).

  (* Split off the validation of an owned return value, so the counted
     implementation can supply it independently of method invocation. *)
  Definition hash_method_calls target : iProp Σ :=
    (fntbl_entry (fn_loc target) (hash_slot_body env) ∗
     loc_in_bounds (hs_runtime env) (ly_size struct_runtime) ∗
     hash_target_pointers profile runtime target_owned env ∗
     hash_diagnostics profile runtime receiver env ∗
     fntbl_entry (method_call (hs_calls env)) (method_call_body (hs_calls env)) ∗
     invoke_empty_spec methods runtime receiver owned target_owned (hs_calls env) ∗
     drop_target_spec methods runtime target_owned (hs_decref env) ∗
     lookup_code symbols ∗
     search_entries methods hash_name runtime receiver descriptor_owned symbols
       (hash_name_addr (hs_runtime env)) ∗
     descriptor_entries methods hash_name runtime receiver descriptor_owned target_owned getter symbols)%I.

  Lemma hash_method_entry_parts target :
    hash_method_entry profile runtime receiver owned descriptor_owned target_owned class
      getter env feature search target ⊣⊢
    hash_method_calls target ∗ finish_entries (limits profile) model runtime owned class env.
  Proof.
    iSplit.
    - iIntros "(Hfn & (Hr & Hp & Hd & Hcall & Hi & Hdrop & Hfinish) & Hl & Hs & Hg)".
      by iFrame.
    - iIntros "[(Hfn & Hr & Hp & Hd & Hcall & Hi & Hdrop & Hl & Hs & Hg) Hfinish]".
      by iFrame.
  Qed.

  Variable locate : hash_slot S -> addr.
  Variable describes : W -> Id -> loc -> Prop.

  Theorem wp_hash_link api hash :
    limits profile = domain64 ->
    hash_code api (hs_dispatch env) -∗
    ⌜hash_missing (hs_dispatch env) = fn_loc (locate DisabledHash)⌝ -∗
    hash_access runtime receiver (hash_lookup profile) (type_ready profile)
      locate describes (hs_dispatch env) -∗
    hash_prepare_spec runtime receiver (hash_lookup profile) (type_ready profile)
      (prepare_type profile) locate describes (hs_dispatch env) -∗
    hash_method_calls (locate PythonHash) -∗ finish_entries domain64 model runtime owned class env -∗
    long_hash_code hash (locate BuiltinIntegerHash) -∗
    long_access (hash_payload model) runtime receiver -∗
    builtin_integer_payload profile runtime receiver -∗
    (∀ s, hash_handler_spec runtime receiver (hash_lookup profile) (hash_handler profile)
      locate (NativeHash s)) -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api.
  Proof.
    iIntros (Hlimits) "Hcode Haddr Haccess Hprepare Hcalls Hfinish Hint Hview Hpayload Hnative".
    iApply (wp_hash_with_slot _ _ _ owned _ class _ _ _
      with "Hcode Haddr Haccess Hprepare [Hcalls Hfinish] [Hint Hview Hpayload] Hnative").
    - iApply (python_slot_from_lookup profile runtime receiver owned descriptor_owned target_owned
        class getter env feature search).
      rewrite hash_method_entry_parts Hlimits. by iFrame.
    - by iApply (builtin_integer_handler _ _ _ _ _ Hlimits with "Hint Hview Hpayload").
  Qed.
End Link.
