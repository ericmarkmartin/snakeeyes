From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects Length Methods.
From SnakeEyes.Iris Require Import Ownership Allocation Reference Contract Effects Size Attributes.

Section Targets.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Implicit Types (h : object_heap Id) (t : method_target Id) (roots : gmultiset Id).

  Definition target_refs t : iProp Σ :=
    (root γ (method_function t) ∗ indicator_root γ id (leading_argument t))%I.

  Definition add_target roots t :=
    let more := roots ⊎ {[+ method_function t +]} in
    match leading_argument t with Some x => more ⊎ {[+ x +]} | None => more end.

  Lemma root_target h roots t :
    target_live h t -> object_store γ h roots ==∗
    object_store γ h (add_target roots t) ∗ target_refs t.
  Proof.
    iIntros ([Hf Hx]) "Hs".
    iMod (root_acquire _ _ _ _ Hf with "Hs") as "[Hs Hf]".
    destruct t as [f [x|]]; last by iFrame.
    iMod (root_acquire _ _ _ x Hx with "Hs") as "[Hs Hx]". by iFrame.
  Qed.

  Lemma root_bound_descriptor h roots x r d k :
    object_at h x r -> descriptor_edges h d k ->
    let t := bind_known k d x (class_id r) in
    object_store γ h roots ==∗ object_store γ h (add_target roots t) ∗ target_refs t.
  Proof.
    iIntros (Hx Hedges t) "Hs". iDestruct (store_closed with "Hs") as %Hclosed.
    iApply (root_target with "Hs"). by apply bind_known_live.
  Qed.

  Lemma root_direct_target {W E Slot} (model : method_model W Id Slot E) w
      roots x r d k :
    let h := graph (method_attrs model) w in
    let t := bind_known k d x (class_id r) in
    object_at h x r -> direct_plan model w d x = Some k -> descriptor_edges h d k ->
    object_store γ h roots ==∗ object_store γ h (add_target roots t) ∗ target_refs t ∗
      ⌜direct_target model d x w = Some t⌝.
  Proof.
    iIntros (heap target Hx Hplan Hedges) "Hs".
    iMod (root_bound_descriptor _ _ _ _ _ _ Hx Hedges with "Hs") as "[$ $]".
    iModIntro. iPureIntro. unfold object_at, heap in Hx. by rewrite /direct_target Hplan Hx.
  Qed.

  Lemma unbound_refs f : root γ f ⊢ target_refs (Target f None).
  Proof. iIntros "H". by iFrame. Qed.

  Lemma root_method_object h roots cls obj t :
    represents_target h cls obj t -> object_store γ h roots ==∗
    object_store γ h (add_target roots t) ∗ target_refs t.
  Proof.
    iIntros (Hrep) "Hs". iDestruct (store_closed with "Hs") as %Hclosed.
    iApply (root_target with "Hs"). eapply represented_live; eassumption.
  Qed.

  (* Allocate a bound method with both strong edges initialized. Hand the
     temporary function and receiver roots back to the graph after the
     wrapper owns those edges. They can refer to the same object. *)
  Lemma materialize_method h roots cls obj f x :
    h !! obj = None -> is_class h cls ->
    let d := method_record cls f x in
    let ready := <[obj := Some d]> h in
    object_store γ h roots -∗ target_refs (Target f (Some x)) ==∗
    object_store γ ready ((roots ∖ {[+ f +]} ∖ {[+ x +]}) ⊎ {[+ obj +]}) ∗
    root γ obj ∗ object_fact γ obj 1 d ∗
    ⌜represents_target ready cls obj (Target f (Some x))⌝.
  Proof.
    iIntros (Hfresh Hclass d ready) "Hs [Hf Hx]".
    iDestruct (root_live with "Hs Hf") as %Hf.
    iDestruct (root_live with "Hs Hx") as %Hx.
    iMod (object_allocate _ _ _ obj d Hfresh with "Hs") as "[Hs Hd]".
    { eapply record_valid_mono; [apply live_insert|by intros y; apply fresh_class_preserved|].
      by apply method_record_valid. }
    iDestruct (object_lookup with "Hs Hd") as %Hobj.
    iMod (root_release with "Hs Hf") as "Hs".
    iMod (root_release with "Hs Hx") as "Hs".
    iMod (root_acquire _ _ _ obj with "Hs") as "[Hs Ho]"; first by exists d.
    by iFrame.
  Qed.

  (* Once no other edge or root retains the wrapper, the selected
     function and implicit argument can outlive it independently. *)
  Lemma retain_and_retire_method h roots cls obj f x :
    obj ∉ roots -> no_incoming h obj -> obj ≠ f -> obj ≠ x ->
    let t := Target f (Some x) in
    object_store γ h roots -∗ object_fact γ obj 1 (method_record cls f x) ==∗
    object_store γ (<[obj := None]> h) (add_target roots t) ∗ retired γ obj ∗ target_refs t.
  Proof.
    iIntros (Hfree Hedges Hf Hx t) "Hs Hd".
    iDestruct (object_lookup with "Hs Hd") as %Hobj.
    iMod (root_method_object _ _ cls obj t Hobj with "Hs") as "[Hs $]".
    iApply (object_retire with "Hs Hd"); last done.
    rewrite /add_target /t /= !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
    tauto.
  Qed.
End Targets.

Section Protocol.
  Context {Σ : gFunctors} `{Countable Id}.
  Context {W E Slot Handle : Type}.
  Variable model : method_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation attrs := (method_attrs model).
  Local Notation target_result := (api_result (method_target Id) E).
  Local Notation result := (api_result Id E).
  Local Notation actuals args := ([∗ list] a ∈ args, hold a)%I.

  Definition success_refs {A : Type} (owns : A -> iProp Σ) (out : api_result A E) :=
    match out with Returned obj => owns obj | Raised _ => emp%I end.

  (* Preparation can call a descriptor. Its contract only applies to the
     attribute actually selected in the input world. *)
  Definition prepare_spec key d (entry : binding Σ Handle target_result) : iProp Σ :=
    (□ ∀ p x w, ⌜find_special attrs key w x = Some d⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry p (prepare_target model d x) w
        (λ out _, receiver p x ∗ success_refs captured out))%I.

  Definition getter_spec key d (entry : binding Σ Handle result) : iProp Σ :=
    (□ ∀ p x w, ⌜find_special attrs key w x = Some d⌝ -∗ receiver p x -∗ runtime w None -∗
      run_effect runtime entry p (descriptor_value attrs d x) w
        (λ out _, receiver p x ∗ success_refs hold out))%I.

  (* The getter has already performed any necessary binding. A success
     transfers its result as a target with no additional argument. *)
  Lemma prepare_via_getter key d get :
    (forall w x, find_special attrs key w x = Some d -> direct_target model d x w = None) ->
    (□ ∀ f, hold f -∗ captured (Target f None)) -∗ getter_spec key d get -∗
    prepare_spec key d (chain_binding get (pure_binding (λ f, Target f None))).
  Proof.
    intros Hgeneral. iIntros "#Htarget #Hget !>" (p x w Hselected) "Hp Hw".
    iPoseProof ("Hget" $! p x w with "[//] Hp Hw") as "H".
    rewrite /run_effect /prepare_target (Hgeneral _ _ Hselected).
    iApply (run_chain runtime _ _ _ _ (λ f, succeed (Target f None)) _ _
      (λ out _, receiver p x ∗ success_refs captured out)%I with "H []").
    - iIntros (e after _) "[$ _]".
    - iIntros (f mid _) "[Hp Hf] Hw". iApply (run_succeed with "Hw").
      iFrame "Hp". by iApply "Htarget".
  Qed.

  Definition target_call_spec args (entry : binding Σ (method_target Id) result) : iProp Σ :=
    (□ ∀ t w, captured t -∗ actuals args -∗ runtime w None -∗
      run_effect runtime entry t (invoke_target model args t) w
        (λ out _, captured t ∗ actuals args ∗ success_refs hold out))%I.

  Definition target_drop_spec (entry : binding Σ (method_target Id) unit) : iProp Σ :=
    (□ ∀ t err w, captured t -∗ runtime w err -∗ run entry t (λ _,
      ∃ after, ⌜drop_target model t err w after⌝ ∗ runtime after err))%I.

  Lemma call_and_release args call drop t w :
    target_call_spec args call -∗ target_drop_spec drop -∗
    captured t -∗ actuals args -∗ runtime w None -∗
    run_effect runtime (cleanup_binding call drop) t
      (cleanup (drop_target model) t (invoke_target model args t)) w
      (λ out _, actuals args ∗ success_refs hold out)%I.
  Proof.
    iIntros "#Hcall #Hdrop Ht Hargs Hw".
    iApply (run_cleanup with "(Hcall Ht Hargs Hw)").
    iIntros (out mid _) "(Ht & Hargs & Hr) Hw".
    iApply (run_wand with "(Hdrop Ht Hw)"). iIntros (u) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Definition method_binding (prepare : binding Σ Handle target_result)
      (call : binding Σ (method_target Id) result) drop :=
    chain_binding prepare (cleanup_binding call drop).

  Lemma run_selected_method key d args prepare call drop p x w :
    find_special attrs key w x = Some d ->
    prepare_spec key d prepare -∗ target_call_spec args call -∗ target_drop_spec drop -∗
    receiver p x -∗ actuals args -∗ runtime w None -∗
    run_effect runtime (method_binding prepare call drop) p (selected_call model args d x) w
      (λ out _, receiver p x ∗ actuals args ∗ success_refs hold out)%I.
  Proof.
    iIntros (Hselected) "#Hprep Hcall Hdrop Hp Hargs Hw".
    iPoseProof ("Hprep" $! p x w with "[//] Hp Hw") as "H".
    iPoseProof (run_effect_frame with "Hargs H") as "H".
    iApply (run_chain with "H []").
    - iIntros (e after _) "(Hargs & Hp & _)". by iFrame.
    - iIntros (t mid _) "(Hargs & Hp & Ht) Hw". iApply (run_effect_frame with "Hp").
      iApply (call_and_release with "Hcall Hdrop Ht Hargs Hw").
  Qed.

  Variable maximum : Z.
  Variable convert_length : Id -> effect W (length_value maximum) E.
  Local Notation size_result := (api_result (length_value maximum) E).
  Local Notation lookup := (find_special attrs length_name).

  Definition length_conversion_spec (entry : binding Σ Id size_result) : iProp Σ :=
    (□ ∀ value w, hold value -∗ runtime w None -∗
      run_effect runtime entry value (convert_length value) w (λ _ _, emp))%I.

  Definition length_binding prepare call drop (convert : binding Σ Id size_result) :=
    chain_binding (method_binding prepare call drop) convert.

  Lemma implement_length_slot d prepare call drop convert :
    prepare_spec length_name d prepare -∗ target_call_spec [] call -∗
    target_drop_spec drop -∗ length_conversion_spec convert -∗
    selected_spec runtime receiver lookup (Some d) (method_length model maximum convert_length d)
      (length_binding prepare call drop convert).
  Proof.
    iIntros "#Hprep #Hcall #Hdrop #Hconvert !>" (p x w Hselected) "Hp Hw".
    iPoseProof (run_selected_method _ _ [] _ _ _ _ _ _ Hselected
      with "Hprep Hcall Hdrop Hp [] Hw") as "H"; first done.
    iApply (run_chain runtime _ convert _ _ convert_length _ _ (λ _ _, receiver p x) with "H []").
    - iIntros (e after _) "[$ _]".
    - iIntros (value mid _) "(Hp & _ & Hvalue) Hw".
      iApply (run_effect_wand with "(Hconvert Hvalue Hw)"). iIntros (out after _) "_". done.
  Qed.

  (* No assumption about the entire slot behavior is needed. Dispatch,
     preparation, a no-extra-arguments call, release, conversion and the
     missing-slot path together suffice for the shared size contract. *)
  Lemma implement_method_size entry prepare call drop convert missing fallback :
    forwards_to_handler runtime receiver lookup
      (λ d, length_binding (prepare d) call drop convert) fallback entry -∗
    (□ ∀ d, prepare_spec length_name d (prepare d)) -∗
    target_call_spec [] call -∗ target_drop_spec drop -∗ length_conversion_spec convert -∗
    selected_spec runtime receiver lookup None (missing_action missing) fallback -∗
    generic_size_spec maximum lookup missing (method_length model maximum convert_length)
      runtime receiver entry.
  Proof.
    iIntros "Hdispatch #Hprepare #Hcall #Hdrop #Hconvert Hmissing".
    iApply (implement_size with "Hdispatch [] Hmissing"). iIntros "!>" (d).
    iApply (implement_length_slot with "(Hprepare) Hcall Hdrop Hconvert").
  Qed.
End Protocol.

Section KnownLength.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W E Slot Handle : Type}.
  Variable model : method_model W Id Slot E.
  Variable maximum : Z.
  Variable convert : Id -> effect W (length_value maximum) E.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable γ : object_names.
  Variable ex : E -> Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Local Notation attrs := (method_attrs model).
  Let runtime := graph_runtime (graph attrs) γ ex rest.

  (* For a function descriptor the body receives exactly [x]. No premise
     about an instance attribute named __len__ is required. *)
  Lemma run_function_length entry p x w q r d c f value n :
    attributes c !! length_name = Some f ->
    direct_plan model w f x = Some FunctionDescriptor ->
    (forall out mid, call_function model f [x] w out mid -> out = Returned value /\ mid = w) ->
    (forall after, drop_target model (Target f (Some x)) None w after -> after = w) ->
    (forall out after, convert value w out after -> out = Returned n /\ after = w) ->
    generic_size_spec maximum (find_special attrs length_name) missing
      (method_length model maximum convert) runtime receiver entry -∗
    object_fact γ x q d -∗ object_fact γ (class_id d) r c -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned n⌝ ∗ object_fact γ x q d ∗
      object_fact γ (class_id d) r c ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hkey Hplan Hcall Hdrop Hconvert) "Hspec Hx Hc Hp Hw".
    iAssert ⌜object_at (graph attrs w) x d⌝%I as %Hx.
    { iDestruct "Hw" as "[Hg _]". iDestruct "Hg" as (roots) "[Hs _]".
      iApply (object_lookup with "Hs Hx"). }
    have Htarget : direct_target model f x w = Some (Target f (Some x))
      by rewrite /direct_target Hplan Hx.
    have Hknown := exact_method_length model maximum convert f x w _ value n
      Htarget Hcall Hdrop Hconvert.
    iApply (run_class_length (graph attrs) (ancestors attrs) maximum missing
      (method_length model maximum convert) γ ex rest receiver entry p x w q r d c f n
      Hkey Hknown with "Hspec Hx Hc Hp Hw").
  Qed.
End KnownLength.

(* A callable can also be its own implicit argument. Build a temporary
   wrapper with two edges to object 1, then extract both roots and retire
   only the wrapper. *)
Example aliased_method_roundtrip `{!objectsG Σ nat} :
  ⊢ |==> ∃ γ (h : object_heap nat) roots,
    object_store γ h roots ∗ retired γ 2 ∗ root γ 1 ∗ root γ 1 ∗
    ⌜2 ≤ multiplicity 1 roots ∧ live h 1⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hmeta]".
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hmeta.
  iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hd]"; [done|done|done|].
  iDestruct (store_closed with "Hs") as %Hclosed.
  iDestruct (initial_class_fact with "Hs Hmeta") as %Hclass.
  iDestruct (object_lookup with "Hs Hd") as %Hobj.
  iMod (root_target _ _ _ (Target 1 (Some 1)) with "Hs") as "[Hs Hrefs]".
  { split; by eexists. }
  iMod (materialize_method _ _ _ 0 2 1 1 with "Hs Hrefs") as "(Hs & Ho & Hmethod & _)".
  { done. }
  { done. }
  iMod (root_release with "Hs Ho") as "Hs".
  iMod (retain_and_retire_method _ _ _ 0 2 1 1 with "Hs Hmethod") as
    "(Hs & Hretired & Hf & Hx)".
  { rewrite elem_of_multiplicity /add_target /=.
    rewrite !multiplicity_difference !multiplicity_disj_union !multiplicity_difference
      !multiplicity_disj_union !multiplicity_singleton_eq !multiplicity_singleton_ne
      ?multiplicity_empty //=. lia. }
  { by apply fresh_no_incoming. }
  { done. }
  { done. }
  iDestruct (aliases_count with "Hs Hf Hx") as %Haliases.
  iDestruct (root_live with "Hs Hx") as %Hlive.
  iModIntro. iExists γ, _, _. by iFrame.
Qed.
