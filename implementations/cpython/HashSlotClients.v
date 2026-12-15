From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Methods Number HashInteger MethodHash HashOverride.
From SnakeEyes.CAPI Require Import Unary Number.
From SnakeEyes.CPython Require Import SizeDispatch MethodDispatch HashDispatch HashApi HashProfile
  HashSlotFrame HashChoice HashSlot.
From SnakeEyes.Examples.Number Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : hash_symbols.

  Definition python_slot_entry target : iProp Σ :=
    (fntbl_entry (fn_loc target) (hash_slot_body env) ∗
     hash_probe_entries profile runtime receiver owned target_owned class env ∗
     method_lookup_spec (hash_methods profile) hash_name runtime receiver target_owned
       (hs_lookup env) (hash_name_addr (hs_runtime env)))%I.

  (* Link just the known Python slot. No contract for another hash
     handler or PyType_Ready is needed on this path. *)
  Theorem wp_python_hash_client client api target p x t w :
    fntbl_entry client (impl_client_hash api) -∗ hash_code api (hs_dispatch env) -∗
    python_slot_entry target -∗ object_type p t -∗ hash_word t (Some target) -∗
    (object_type p t -∗ hash_word t (Some target) -∗ receiver p x ∗ runtime w None) -∗
    WP call_ptr client p {{ hash_action_post runtime receiver (python_hash profile x) p x w }}.
  Proof.
    iIntros "Hclient Hcode (Hfn & Hentries & Hlookup) Htype Hhash Hclose".
    iApply (wp_forward_ptr with "Hclient").
    iApply (wp_hash_dispatch _ _ _ _ _ false with "Hcode Htype Hhash").
    iIntros "Htype Hhash". iDestruct ("Hclose" with "Htype Hhash") as "[Hp Hw]".
    by iApply (wp_slot_tp_hash with "Hfn Hentries Hlookup Hp Hw").
  Qed.

  Variable locate : hash_slot S -> addr.
  Variable describes : W -> Id -> loc -> Prop.
  Local Notation handler :=
    (hash_handler_spec runtime receiver (hash_lookup profile) (hash_handler profile) locate).

  (* Alternatively install the handler in the full profile. The
     unhashable diagnostic is shared by the dispatcher and Python slot. *)
  Theorem wp_hash_with_slot api :
    hash_code api (hs_dispatch env) -∗
    ⌜hash_missing (hs_dispatch env) = fn_loc (locate DisabledHash)⌝ -∗
    hash_access runtime receiver (hash_lookup profile) (type_ready profile)
      locate describes (hs_dispatch env) -∗
    hash_prepare_spec runtime receiver (hash_lookup profile) (type_ready profile)
      (prepare_type profile) locate describes (hs_dispatch env) -∗
    python_slot_entry (locate PythonHash) -∗
    handler BuiltinIntegerHash -∗ (∀ s, handler (NativeHash s)) -∗
    hash_spec runtime receiver (resolve_hash profile) (disabled profile) (invoke_hash profile) api.
  Proof.
    iIntros "#Hcode %Haddr #Haccess #Hprepare (#Hfn & #Hentries & #Hlookup) #Hint #Hnative".
    iPoseProof (python_hash_handler _ _ _ _ _ _ _ locate with "Hfn Hentries Hlookup") as "#Hpy".
    iPoseProof "Hentries" as "(_ & _ & (#Herr & _ & #Hformat) & _)".
    iPoseProof ("Hformat" $! None) as "#Hmessage".
    iDestruct (wp_profile_hash profile runtime receiver locate describes (hs_dispatch env)
      (hs_diagnostic env) api with "[$Hcode $Herr] [$Haccess $Hmessage]
        [$Hprepare $Hpy $Hint $Hnative]") as "[$ _]"; done.
  Qed.
End Clients.

Section Examples.
  Context `{!refinedcG Σ}.
  Variable runtime : hash_world -> option hash_failure -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable target_owned : loc -> method_target nat -> iProp Σ.
  Variable class : hash_world -> hash_failure -> loc.
  Local Notation profile := (example domain64).

  Corollary wp_python_hash_case mode client api env target p t :
    hash_lookup profile (start mode) 4%nat = Some PythonHash ->
    fntbl_entry client (impl_client_hash api) -∗ hash_code api (hs_dispatch env) -∗
    python_slot_entry profile runtime receiver owned target_owned class env target -∗
    object_type p t -∗ hash_word t (Some target) -∗
    (object_type p t -∗ hash_word t (Some target) -∗
      receiver p 4%nat ∗ runtime (start mode) None) -∗
    WP call_ptr client p {{ v, receiver p 4%nat ∗
      ⌜val_to_Z v ssize_t = Some (encode_result hash_Z (-1) (final_result domain64 mode)).1⌝ ∗
      runtime (final_world (maximum:=max_int ssize_t) mode)
        (encode_result hash_Z (-1) (final_result domain64 mode)).2 }}.
  Proof.
    iIntros (Hslot) "Hclient Hcode Hslot Htype Hword Hclose".
    iPoseProof (wp_python_hash_client with "Hclient Hcode Hslot Htype Hword Hclose") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hanswer".
    apply (python_slot profile _ _ _ _ Hslot) in Hstep.
    apply (hash_example domain64 mode) in Hstep as [-> ->].
    by destruct (final_result domain64 mode).
  Qed.
End Examples.
