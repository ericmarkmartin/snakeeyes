From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Result Length.
From SnakeEyes.Iris Require Import Ownership Contract Reference Size.

Section Targets.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {Slot : Type}.
  Variable γ : object_names.
  Variable h : object_heap Id.
  Variable ancestors : Id -> list Id.
  Variable slots : Id -> descriptor_slots Slot.

  (* Take a root before handing control to code that can mutate the
     class, the instance, or the descriptor itself. The root guarantees
     liveness and makes no promise that the lookup will still agree. *)
  Lemma root_read_target roots x key y :
    read_target (read_field h ancestors slots x key) = Some y ->
    object_store γ h roots ==∗ object_store γ h (roots ⊎ {[+ y +]}) ∗ root γ y.
  Proof.
    iIntros (Hread) "Hs". iDestruct (store_closed with "Hs") as %Hclosed.
    iApply (root_acquire with "Hs"). eapply read_target_live; eassumption.
  Qed.

  Lemma root_setter roots x key d f :
    write_field h ancestors slots x key = CallSetter d f ->
    object_store γ h roots ==∗ object_store γ h (roots ⊎ {[+ d +]}) ∗ root γ d.
  Proof.
    iIntros (Hset) "Hs". iDestruct (store_closed with "Hs") as %Hclosed.
    iApply (root_acquire with "Hs"). eapply setter_live; eassumption.
  Qed.

  Lemma root_special_method roots x key y :
    class_field h ancestors x key = Some y ->
    object_store γ h roots ==∗ object_store γ h (roots ⊎ {[+ y +]}) ∗ root γ y.
  Proof.
    iIntros (Hclass) "Hs". iDestruct (store_closed with "Hs") as %Hclosed.
    iApply (root_acquire with "Hs"). eapply class_field_live; eassumption.
  Qed.

  Lemma root_own_method roots x d c q r key y :
    attributes c !! key = Some y ->
    object_store γ h roots -∗ object_fact γ x q d -∗ object_fact γ (class_id d) r c ==∗
    object_store γ h (roots ⊎ {[+ y +]}) ∗ object_fact γ x q d ∗
    object_fact γ (class_id d) r c ∗ root γ y ∗ ⌜class_field h ancestors x key = Some y⌝.
  Proof.
    iIntros (Hfield) "Hs Hx Hc".
    iDestruct (object_lookup with "Hs Hx") as %Hx.
    iDestruct (object_lookup with "Hs Hc") as %Hc.
    have Hmethod := class_field_here _ ancestors _ _ _ _ _ Hx Hc Hfield.
    iMod (root_special_method _ _ _ _ Hmethod with "Hs") as "[Hs Hy]".
    iModIntro. by iFrame.
  Qed.
End Targets.

Section Access.
  Context {Σ : gFunctors} `{Countable Id}.
  Context {W E Slot Handle : Type}.
  Variable model : attribute_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.

  (* An object-returning binding accounts for ownership of the returned
     handle. Both argument resources are restored in the resulting world. *)
  Definition read_spec (api : binding Σ (Handle * Handle) (api_result Id E)) :=
    (□ ∀ p q x name w, receiver p x -∗ receiver q name -∗ runtime w None -∗
       run api (p, q) (λ out, receiver p x ∗ receiver q name ∗
         ∃ after, ⌜generic_get model x name w out after⌝ ∗ runtime after (pending_error out)))%I.

  Lemma run_read_value api p q x name w key y :
    plain_name model w x name = Some key ->
    read_route_at model w x key = ReadValue y ->
    read_spec api -∗ receiver p x -∗ receiver q name -∗ runtime w None -∗
    run api (p, q) (λ out, receiver p x ∗ receiver q name ∗
      ⌜out = Returned y⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hkey Hroute) "#Hapi Hp Hq Hw".
    iApply (run_wand with "(Hapi Hp Hq Hw)"). iIntros (out) "($ & $ & H)".
    iDestruct "H" as (after Hget) "Hw".
    rewrite /generic_get Hkey Hroute in Hget. destruct Hget as [-> ->]. by iFrame.
  Qed.

  Lemma run_read_getter api p q x name w key d g :
    plain_name model w x name = Some key ->
    read_route_at model w x key = CallGetter d g ->
    read_spec api -∗ receiver p x -∗ receiver q name -∗ runtime w None -∗
    run api (p, q) (λ out, receiver p x ∗ receiver q name ∗
      ∃ after, ⌜invoke_get model g d x w out after⌝ ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hkey Hroute) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" with "Hp Hq Hw") as "H".
    by iEval (rewrite /generic_get Hkey Hroute) in "H".
  Qed.

  (* Passing no value requests deletion. The argument protocol belongs
     to the binding and distinguishes that case from a handle to None. *)
  Variable argument : Handle -> option Id -> iProp Σ.

  Definition write_spec (api : binding Σ (Handle * Handle * Handle) (api_result unit E)) :=
    (□ ∀ p k q x name value w, ⌜~ is_class (graph model w) x⌝ -∗
       receiver p x -∗ receiver k name -∗ argument q value -∗ runtime w None -∗
       run api (p, k, q) (λ out, receiver p x ∗ receiver k name ∗ argument q value ∗
         ∃ after, ⌜generic_set model x name value w out after⌝ ∗ runtime after (pending_error out)))%I.

  Variable dictionaries : dictionary_model W Id E.

  Definition dict_read_spec (api : binding Σ Handle (api_result Id E)) :=
    unary_spec runtime receiver (generic_get_dict dictionaries) api.

  Definition dict_write_spec (api : binding Σ (Handle * Handle) (api_result unit E)) :=
    (□ ∀ p q x value w, ⌜replace_allowed dictionaries w x⌝ -∗
       receiver p x -∗ argument q value -∗ runtime w None -∗
       run api (p, q) (λ out, receiver p x ∗ argument q value ∗
         ∃ after, ⌜generic_set_dict dictionaries x value w out after⌝ ∗
                   runtime after (pending_error out)))%I.
End Access.

(* A Python-defined __len__ is selected on the class. The invocation
   relation includes binding this attribute to the receiver and converting
   the callback result to a length. Native slots need not use this model. *)
Definition length_name : list Z := [95; 95; 108; 101; 110; 95; 95]%Z.

Section Method.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W Handle E : Type}.
  Variable objects : W -> object_heap Id.
  Variable ancestors : W -> Id -> list Id.
  Variable maximum : Z.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable invoke : Id -> Id -> W -> api_result (length_value maximum) E -> W -> Prop.
  Variable γ : object_names.
  Variable exception_object : E -> Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Let runtime := graph_runtime objects γ exception_object rest.

  Definition length_method w x := class_field (objects w) (ancestors w) x length_name.

  Lemma run_class_length entry p x w q r d c method n :
    attributes c !! length_name = Some method ->
    (forall out after, invoke method x w out after -> out = Returned n /\ after = w) ->
    generic_size_spec maximum length_method missing invoke runtime receiver entry -∗
    object_fact γ x q d -∗ object_fact γ (class_id d) r c -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, ⌜out = Returned n⌝ ∗ object_fact γ x q d ∗
      object_fact γ (class_id d) r c ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hfield Hmethod) "Hapi Hx Hc Hp Hw".
    iAssert ⌜length_method w x = Some method⌝%I as %Hlookup.
    { iDestruct "Hw" as "[Hstate _]". iDestruct "Hstate" as (roots) "[Hstore _]".
      iDestruct (object_lookup with "Hstore Hx") as %Hx.
      iDestruct (object_lookup with "Hstore Hc") as %Hc.
      iPureIntro. eapply class_field_here; eassumption. }
    iPoseProof (run_size_known_length maximum length_method missing invoke runtime receiver
      entry p x w method n Hlookup Hmethod with "Hapi Hp Hw") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (out) "($ & $ & $)". by iFrame.
  Qed.
End Method.
