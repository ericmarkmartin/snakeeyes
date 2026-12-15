From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Methods Effects Result VectorArguments.
From SnakeEyes.Iris Require Import Ownership Allocation RootList Reference Contract Effects Methods.

Section Roots.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Implicit Types (a : vector_args Id) (names : option Id) (t : method_target Id).

  Definition argument_roots names a : iProp Σ :=
    list_roots γ (vector_members names a).

  Lemma acquire_arguments {Key : Type} (key_of : Id -> option Key) h roots names a :
    valid_vector key_of h names a -> object_store γ h roots ==∗
    object_store γ h (roots ⊎ list_to_set_disj (vector_members names a)) ∗
    argument_roots names a.
  Proof.
    iIntros (Hvalid) "Hs". iDestruct (store_closed with "Hs") as %Hclosed.
    iApply (acquire_list_roots with "Hs"). by eapply valid_vector_members.
  Qed.

  Lemma release_arguments h roots names a :
    object_store γ h roots -∗ argument_roots names a ==∗
    object_store γ h (roots ∖ list_to_set_disj (vector_members names a)).
  Proof. apply release_list_roots. Qed.

  Lemma retain_argument h roots names a (i : nat) x :
    vector_values a !! i = Some x ->
    object_store γ h roots -∗ argument_roots names a ==∗
    object_store γ h (roots ⊎ {[+ x +]}) ∗ argument_roots names a ∗ root γ x.
  Proof.
    intros Hi. apply retain_list_member. rewrite /vector_members elem_of_app.
    left. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma retain_keyword_value h roots names a i key value :
    vector_keywords a !! i = Some (key, value) ->
    object_store γ h roots -∗ argument_roots names a ==∗
    object_store γ h (roots ⊎ {[+ value +]}) ∗ argument_roots names a ∗ root γ value.
  Proof. intros Hi. exact (retain_argument _ _ _ _ _ _ (proj2 (keyword_position _ _ _ _ Hi))). Qed.

  (* A callee may return a borrowed input as an independently rooted
     result. Closing the argument frame then drops exactly its own roots. *)
  Lemma return_keyword {Key : Type} (key_of : Id -> option Key) h roots names a i key value :
    valid_vector key_of h names a -> vector_keywords a !! i = Some (key, value) ->
    object_store γ h roots ==∗ object_store γ h (roots ⊎ {[+ value +]}) ∗ root γ value.
  Proof.
    iIntros (Hvalid Hi) "Hs".
    iMod (acquire_arguments key_of _ _ _ _ Hvalid with "Hs") as "[Hs Hargs]".
    iMod (retain_keyword_value _ _ _ _ _ _ _ Hi with "Hs Hargs") as "(Hs & Hargs & $)".
    iMod (release_arguments with "Hs Hargs") as "Hs".
    replace ((roots ⊎ list_to_set_disj (vector_members names a) ⊎ {[+ value +]}) ∖
      list_to_set_disj (vector_members names a)) with (roots ⊎ {[+ value +]}) by multiset_solver.
    by iFrame.
  Qed.

  (* Forwarding moves the receiver root into the actuals without a
     duplicate. After the call the same equivalence recovers the target. *)
  Lemma forward_argument_roots t names a :
    target_refs γ t ∗ argument_roots names a ⊣⊢
    root γ (method_function t) ∗ argument_roots names (method_vector t a).
  Proof.
    destruct t as [f [x|]]; rewrite /target_refs /argument_roots /indicator_root /=.
    - by rewrite members_prepend list_roots_cons assoc.
    - by rewrite right_id.
  Qed.

  Lemma positional_roots args :
    argument_roots None (VectorArgs args []) ⊣⊢ list_roots γ args.
  Proof. by rewrite /argument_roots /vector_members /vector_values /= !right_id_L. Qed.
End Roots.

Section Call.
  Context {Key W E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.

  Definition vector_runtime w err : iProp Σ :=
    (∃ roots, object_store γ (heap w) roots ∗ rest w err)%I.

  Lemma vector_members_live w err names a :
    vector_runtime w err -∗ argument_roots γ names a -∗
    ⌜Forall (live (heap w)) (vector_members names a)⌝.
  Proof.
    iIntros "Hw Hargs". iDestruct "Hw" as (roots) "[Hs _]".
    iApply (list_roots_live with "Hs Hargs").
  Qed.

  Variable key_of : W -> Id -> option Key.
  Variable invoke : Id -> vector_args Id -> effect W Id E.
  Variable storage : list Id -> iProp Σ.
  Local Notation entry_type := (binding Σ (Id * option Id * vector_args Id) (api_result Id E)).

  (* The binding supplies access to the argument array. Logical roots
     keep the identities alive while the interpretation of objects in
     the world is allowed to change. *)
  Definition vector_call_spec (entry : entry_type) : iProp Σ :=
    (□ ∀ f names a w, ⌜valid_vector (key_of w) (heap w) names a⌝ -∗ root γ f -∗
       argument_roots γ names a -∗ storage (vector_values a) -∗ vector_runtime w None -∗
       run_effect vector_runtime entry (f,names,a) (invoke f a) w
         (λ out _, root γ f ∗ argument_roots γ names a ∗ storage (vector_values a) ∗
           success_refs (root γ) out))%I.

  Lemma run_vector_guarded entry f names a w :
    valid_vector (key_of w) (heap w) names a ->
    vector_call_spec entry -∗ root γ f -∗ argument_roots γ names a -∗
    storage (vector_values a) -∗ vector_runtime w None -∗
    run_effect vector_runtime entry (f,names,a) (invoke f a) w
      (λ out after, root γ f ∗ argument_roots γ names a ∗ storage (vector_values a) ∗
        success_refs (root γ) out ∗ ⌜Forall (live (heap after)) (vector_members names a)⌝)%I.
  Proof.
    iIntros (Hv) "#Hcall Hf Hargs Hmem Hw".
    iApply (run_wand with "(Hcall [//] Hf Hargs Hmem Hw)").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[(Hf & Hargs & Hmem & Hout) Hw]".
    iDestruct (vector_members_live with "Hw Hargs") as %Hlive.
    iExists after. by iFrame.
  Qed.
End Call.

Section Target.
  Context {W E Slot Key : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable key_of : W -> Id -> option Key.
  Variable model : method_model W Id Slot E.
  Variable with_keywords : Id -> vector_args Id -> effect W Id E.
  Local Notation runtime := (vector_runtime γ heap rest).
  Local Notation result := (api_result Id E).
  Local Notation entry_type := (binding Σ (Id * option Id * vector_args Id) result).

  Definition positional_target (entry : entry_type) (args : list Id) : binding Σ (method_target Id) result.
  Proof.
    refine {| run := λ t Φ, run entry (method_function t, None,
      method_vector t (VectorArgs args [])) Φ |}.
    iIntros (t Φ Ψ) "H Hk". iApply (run_wand with "H Hk").
  Defined.

  (* Lists here are passed by value. A binding with physical array
     storage must additionally supply its own packing protocol. *)
  Lemma implement_positional_target entry args :
    vector_call_spec γ heap rest key_of (vector_function model with_keywords)
      (λ _, emp%I) entry -∗
    target_call_spec model runtime (root γ) (target_refs γ) args (positional_target entry args).
  Proof.
    iIntros "#Hcall !>" (t w) "Ht Hargs Hw".
    set (a := method_vector t (VectorArgs args [])).
    iAssert (root γ (method_function t) ∗ argument_roots γ None a)%I with "[Ht Hargs]"
      as "[Hf Hargs]".
    { rewrite /a -forward_argument_roots positional_roots. by iFrame. }
    iDestruct (vector_members_live with "Hw Hargs") as %Hlive.
    have Hvalid : valid_vector (key_of w) (heap w) None a.
    { apply valid_without_names. split; first done.
      rewrite /a /vector_members /vector_values /method_vector /= !right_id_L in Hlive.
      done. }
    iPoseProof ("Hcall" $! (method_function t) None a w with "[//] Hf Hargs [] Hw")
      as "H"; first done.
    rewrite /a invoke_positional.
    iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Hargs & _ & Hout) Hw]".
    iCombine "Hf Hargs" as "Hinput". rewrite -forward_argument_roots positional_roots.
    iDestruct "Hinput" as "[Ht Hargs]". iExists after. by iFrame.
  Qed.
End Target.

(* The positional argument, keyword name and keyword value are all one
   object. Its result root survives dropping every argument root and
   retiring the names tuple. *)
Example aliased_keyword_result `{!objectsG Σ nat} :
  ⊢ |==> ∃ γ h, object_store γ h {[+ 1 +]} ∗ root γ 1 ∗ retired γ 2 ∗ ⌜live h 1⌝.
Proof.
  iMod (new_interpreter_class 0) as (γ) "[Hs Hcls]".
  iDestruct (initial_class_fact with "Hs Hcls") as %Hcls.
  iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Harg]"; [done|done|done|].
  iDestruct (object_lookup with "Hs Harg") as %Harg.
  iDestruct (initial_class_fact with "Hs Hcls") as %Hcls'.
  iDestruct (store_closed with "Hs") as %Hclosed.
  iMod (allocate_initialized _ _ _ 2 0 (TupleItems [1]) with "Hs")
    as "[Hs Htuple]"; [done|done| |].
  { intros y Hy. rewrite list_elem_of_singleton in Hy. subst y. by eexists. }
  iDestruct (object_lookup with "Hs Htuple") as %Htuple.
  iDestruct (object_lookup with "Hs Harg") as %Harg'.
  iMod (return_keyword γ (λ x, if Nat.eqb x 1 then Some tt else None) _ _ (Some 2)
    (VectorArgs [1] [(1,1)]) 0 1 1 with "Hs") as "[Hs Hr]"; [|done|].
  { split.
    - constructor; first by eexists. constructor; first by eexists. constructor.
    - split; first by eexists. split; first by set_solver.
      constructor; [by set_solver|constructor]. }
  rewrite left_id_L. iMod (object_retire with "Hs Htuple") as "[Hs #Hdead]".
  { by rewrite gmultiset_elem_of_singleton. }
  { by apply fresh_no_incoming. }
  iDestruct (root_live with "Hs Hr") as %Hlive.
  iModIntro. iExists γ, _. by iFrame "Hs Hr Hdead".
Qed.
