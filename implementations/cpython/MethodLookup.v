From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Methods.
From SnakeEyes.CAPI Require Import Unary Binary Branch Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe Thread MethodDispatch
  MethodLookupFrame MethodLookupModel MethodBinding.

Local Open Scope string_scope.

Section Lookup.
  Context `{!refinedcG Σ} {W A E : Type} `{Countable Id}.
  Variable model : method_model W Id A E.
  Variable key : list Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver descriptor_owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable locate : A -> addr.
  Variable env : lookup_symbols.
  Variable name : loc.

  Local Notation find := (find_special (method_attrs model) key).

  Theorem wp_lookup_maybe_method :
    lookup_code env -∗
    search_entries model key runtime receiver descriptor_owned env name -∗
    descriptor_entries model key runtime receiver descriptor_owned target_owned locate env -∗
    method_lookup_spec model key runtime receiver target_owned (ml_lookup env) name.
  Proof.
    iIntros "(#Hfn & #Htype & #Hfeature) #Hsearch #Hdescriptor !>" (p x w u) "Hp Hw Hu".
    iDestruct ("Hsearch" with "Hp Hw") as (owner) "[Hobj Hcall]".
    iApply (wp_lookup_frame with "Hfn").
    iIntros (f Ha Hb Hc) "Ha Hb Hc Hr Htemps". lookup_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_receiver_type _ _ p owner Ha with "Htype") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iApply (wp_wand with "(Hcall Hobj)"). iIntros (v) "(Hfound & Hp & Hw)".
    destruct (find w x) as [d|] eqn:Hfind.
    - iDestruct "Hfound" as (r ->) "[#Hbounds Hdesc]".
      iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
      iIntros (Hr) "Hr". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply (wp_test_nonnull with "Hbounds"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      lookup_jump. by iApply (wps_bind_method with
        "Htype Hfeature Hdescriptor Hp Hdesc Hw Hu Ha Hb Hc Hr Htemps").
    - iDestruct "Hfound" as %->.
      iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
      iIntros (Hr) "Hr". wps_bind. iApply wp_left_operand.
      iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
      iApply wp_is_null; first apply val_to_of_loc. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      lookup_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr".
      iFrame "Ha Hb Hc Hr Htemps". iExists None, w. iSplit; last by iFrame.
      iPureIntro. by rewrite /lookup_step Hfind.
  Qed.
End Lookup.
