From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules TypeInfo.
From SnakeEyes.CAPI Require Import Unary Binding Observation Reference TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code Proof.
From SnakeEyes.CPython Require Import Fields SequenceCheck GCNewCode GCType TypeModuleCode
  ModuleFields ModuleError TypeModule TypeModuleState.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Known.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable cls m : O.
  Variable p : loc.
  Variable d : module_data O loc.

  (* A known class has an associated, registered module. Its state may
     be null. The proof needs no permission to dereference that result. *)
  Definition known_module w :=
    heap_type model w cls = true ∧ associated model w cls = Some m ∧
    live w m ∧ address w m = p ∧ modules (registry model) w m = Some d.

  Definition known_module_fields h : iProp Σ :=
    (∃ flags state, ⌜feature flags 512 = true⌝ ∗ collector_flags h flags ∗
      module_link h p ∗ ⌜pointer_value (val_of_loc state) (Modules.state d)⌝ ∗
      module_word p "md_state" state)%I.

  Definition known_class h c := (⌜c = cls⌝ ∗ known_module_fields h)%I.
  Definition known_runtime w (_ : option E) : iProp Σ := ⌜known_module w⌝%I.

  Lemma known_origin :
    ⊢ origin_access model known_runtime known_class live address.
  Proof.
    iIntros "!>" (h c w _) "[%Heq Hfields] %Hw". subst c.
    iDestruct "Hfields" as (flags s Hflags) "(Hcell & Hlink & %Hs & Hstate)".
    destruct Hw as (Hheap & Hm & Hlive & Hp & Hd).
    iDestruct (field_bounds with "Hstate") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _]. change (1 ≤ p.2) in Hlo.
    iExists flags, p. rewrite /origin Hheap Hm /origin_fields.
    iSplit; first done. iSplit.
    { iPureIntro. rewrite /borrowed val_to_of_loc Hp. repeat split; try done. lia. }
    iFrame "Hcell Hlink". iSplitR; first by iModIntro; iApply wp_if_precond_alloc.
    iIntros "Hcell [Hlink _]". iSplitL; last by rewrite /known_runtime /known_module.
    iSplit; first done. iExists flags, s. by iFrame.
  Qed.

  Lemma known_state :
    ⊢ module_state_access model known_runtime known_class address.
  Proof.
    iIntros "!>" (h c x w _ Horigin) "[%Heq Hfields] %Hw". subst c.
    iDestruct "Hfields" as (flags s Hflags) "(Hcell & Hlink & %Hs & Hstate)".
    destruct Hw as (Hheap & Hm & Hlive & Hp & Hd).
    rewrite /origin Hheap Hm in Horigin. injection Horigin as <-.
    iExists d, s. rewrite Hp. iFrame "Hstate". iSplit; first done. iSplit; first done.
    iIntros "Hstate". iSplitL; last by rewrite /known_runtime /known_module.
    iSplit; first done. iExists flags, s. by iFrame.
  Qed.

  Lemma known_module_client client api get read env test :
    fntbl_entry client (impl_client_type_state api) -∗
    fntbl_entry api (impl_PyType_GetModuleState get read) -∗
    fntbl_entry get (get_module_impl env test) -∗ fntbl_entry test impl__PyType_HasFeature -∗
    fntbl_entry read impl__PyModule_GetState -∗
    state_api model known_runtime known_class client.
  Proof.
    iIntros "Hclient Hapi Hget Htest Hread".
    iApply (wp_module_state_client _ _ _ live address
      with "Hclient Hapi Hget Htest Hread [] [] [] []").
    - iApply known_origin.
    - iIntros "!>" (h c w _ Hstatic) "[%Heq _] %Hw". subst c.
      destruct Hw as [Hheap _]. by rewrite /module_problem_at Hheap in Hstatic.
    - iIntros "!>" (h c w _ Hmissing) "[%Heq _] %Hw". subst c.
      destruct Hw as (_ & Hm & _). destruct Hmissing as [_ Hnone]. congruence.
    - iApply known_state.
  Qed.

  Theorem wp_known_module_state client api get read env test h w :
    usable model w cls -> known_module w ->
    fntbl_entry client (impl_client_type_state api) -∗
    fntbl_entry api (impl_PyType_GetModuleState get read) -∗
    fntbl_entry get (get_module_impl env test) -∗ fntbl_entry test impl__PyType_HasFeature -∗
    fntbl_entry read impl__PyModule_GetState -∗ known_module_fields h -∗
    WP call_ptr client h {{ r, ⌜pointer_value r (Modules.state d)⌝ ∗ known_module_fields h }}.
  Proof.
    iIntros (Hcls Hw) "Hclient Hapi Hget Htest Hread Hfields".
    iPoseProof (known_module_client with "Hclient Hapi Hget Htest Hread") as "#Hstate".
    iPoseProof ("Hstate" $! h cls w with "[] [$Hfields] []") as "Hcall"; try done.
    iApply (wp_wand with "Hcall"). iIntros (r) "[[_ Hfields] Hpost]".
    iDestruct "Hpost" as (out after Hstep Hr) "_".
    destruct Hw as (Hheap & Hm & _ & _ & Hd).
    destruct Hstep as (first & mid & Hfirst & Hafter).
    have Horigin : origin model w cls = Some m by rewrite /origin Hheap.
    destruct (module_found model Direct cls w m first mid Horigin Hfirst) as [-> ->].
    destruct Hafter as (d' & Hd' & -> & _). rewrite Hd in Hd'. injection Hd' as <-.
    by iFrame.
  Qed.
End Known.
