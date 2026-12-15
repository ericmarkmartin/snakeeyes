From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Methods Number MethodHash.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import HashSlotCode HashSlotFrame HashApi HashChoice
  HashInvoke MethodDispatch IndexError HashNone.

Local Open Scope string_scope.

Definition lookup_hash_expr env f :=
  Call (Val (hs_lookup env))
    [(use{PtrOp} (Val (hs_self f)))%E; AddrOf (hash_name_expr (hs_runtime env));
      AddrOf (Val (hs_unbound f))].

Section Lookup.
  Context `{!refinedcG Σ}.

  (* Address-taking at each enclosing struct uses the allocation of
     _PyRuntime. The external lookup contract receives exactly this
     interned identifier and the address of the unbound local. *)
  Lemma wp_lookup_hash env f p (Φ : val -> iProp Σ) :
    has_layout_loc (hs_self f) void* ->
    loc_in_bounds (hs_runtime env) (ly_size struct_runtime) -∗ hs_self f ↦ val_of_loc p -∗
    (hs_self f ↦ val_of_loc p -∗
      WP lookup_method (hs_lookup env) p (hash_name_addr (hs_runtime env))
        (hs_unbound f) {{ Φ }}) -∗
    WP lookup_hash_expr env f {{ Φ }}.
  Proof.
    iIntros (Ha) "#Hruntime Ha Hnext".
    rewrite /lookup_hash_expr /AddrOf. iApply wp_call_bind. iApply @wp_value.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (read_hash_name with "Hruntime") as "#Hname".
    iApply "Hname". iIntros "_". iApply @wp_value. by iApply "Hnext".
  Qed.

  Lemma lookup_value_layout {Id E}
      (target_owned : loc -> method_target Id -> iProp Σ)
      x u (out : option (api_result (method_target Id) E)) v :
    lookup_value target_owned x u out v -∗ ⌜has_layout_val v void*⌝.
  Proof.
    iIntros "H". destruct out as [[t|e]|].
    - iDestruct "H" as (fn ->) "_". iPureIntro. apply val_of_loc_n_length.
    - iDestruct "H" as "[-> _]". iPureIntro. apply val_of_loc_n_length.
    - iDestruct "H" as "[-> _]". iPureIntro. apply val_of_loc_n_length.
  Qed.
End Lookup.

Section Slot.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : hash_symbols.

  Definition hash_probe_entries : iProp Σ :=
    (loc_in_bounds (hs_runtime env) (ly_size struct_runtime) ∗
     hash_target_pointers profile runtime target_owned env ∗
     hash_diagnostics profile runtime receiver env ∗
     hash_invoke_entries profile runtime receiver owned target_owned class env)%I.

  Local Notation lookup :=
    (method_lookup_spec (hash_methods profile) hash_name runtime receiver target_owned
      (hs_lookup env) (hash_name_addr (hs_runtime env))).

  Theorem wp_slot_tp_hash api p x w :
    fntbl_entry api (hash_slot_body env) -∗ hash_probe_entries -∗ lookup -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ hash_action_post runtime receiver (python_hash profile x) p x w }}.
  Proof.
    iIntros "Hfn (#Hr & #Hpointers & #Herr & #Hentries) #Hlookup Hp Hw".
    iApply (wp_hash_frame with "Hfn").
    iIntros (f Ha) "Ha Hb (Ho & Hu & Hd) Hres Hh".
    iApply (wps_goto _ _ _ (Val (hs_func f) <-{PtrOp} lookup_hash_expr env f;
      HashNone.after_lookup env f)%E); [reflexivity|iNext].
    wps_bind.
    iApply (wp_lookup_hash _ _ _ _ Ha with "Hr Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hlookup Hp Hw Hu)"). iIntros (v) "H".
    iAssert (⌜has_layout_val v void*⌝)%I as %Hv.
    { iDestruct "H" as (out after) "(_ & Hvalue & _)". by iApply (lookup_value_layout with "Hvalue"). }
    iApply (wps_store _ _ _ PtrOp with "Hb"); first done. iIntros (Hb) "Hb".
    by iApply (wps_hash_choice with "Hpointers Herr Hentries H Ha Hb Ho Hd Hres Hh").
  Qed.

  Corollary python_hash_handler (locate : hash_slot S -> addr) :
    fntbl_entry (fn_loc (locate PythonHash)) (hash_slot_body env) -∗
    hash_probe_entries -∗ lookup -∗
    hash_handler_spec runtime receiver (hash_lookup profile) (hash_handler profile) locate PythonHash.
  Proof.
    iIntros "#Hfn #Hentries #Hlookup !>" (p x w) "_ Hp Hw".
    by iApply (wp_slot_tp_hash with "Hfn Hentries Hlookup Hp Hw").
  Qed.
End Slot.
